module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
This module formalizes the representative data `G = (N, E, s, t)` of a bounded system from
Axioms 1, 3, and 4:

* Axiom 1: Every directed channel `e : Channel` has both its source `src e` and target
  `tgt e` inside `Node`; no external half-edges or boundary exchanges exist.
* Axiom 3: `Node` is a bare type carrying no primitive labels or intrinsic attributes;
  only structural properties invariant under isomorphism survive.
* Axiom 4: `Channel` is a type of directed channels with source and target maps
  `src, tgt : Channel → Node`, allowing parallel channels between the same pair of nodes.
-/

@[expose] public section

universe u

/-- A closed directed multigraph `G = (N, E, s, t)` consisting of a type `Node` of nodes, a type
`Channel` of directed channels, and source and target maps `src, tgt : Channel → Node`. -/
structure DirectedMultigraph : Type (u + 1) where
  /-- The carrier type `N` of nodes, with no primitive labels or intrinsic attributes. -/
  Node : Type u
  /-- The carrier type `E` of directed communication channels. -/
  Channel : Type u
  /-- The source node map `s : E → N`. -/
  src : Channel → Node
  /-- The target node map `t : E → N`. -/
  tgt : Channel → Node

namespace DirectedMultigraph

variable (G : DirectedMultigraph.{u})

/-- The subtype of realized directed channels in `G` with source `u` and target `v`. -/
abbrev ChannelBetween (u v : G.Node) : Type u :=
  { e : G.Channel // G.src e = u ∧ G.tgt e = v }

/-- Every channel belongs to a unique `(src e, tgt e)` fiber of `ChannelBetween`. -/
def channelEquivSigma :
    G.Channel ≃ Σ p : G.Node × G.Node, G.ChannelBetween p.1 p.2 where
  toFun e := ⟨(G.src e, G.tgt e), ⟨e, rfl, rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv
    | ⟨(_, _), ⟨_, rfl, rfl⟩⟩ => rfl

/-- Direct adjacency relation: `G.Adj u v` holds iff at least one channel `u → v` exists. -/
def Adj (u v : G.Node) : Prop :=
  Nonempty (G.ChannelBetween u v)

/-- Type synonym for `G.Node` used to equip `G` with a `Quiver` instance without causing typeclass
collisions when distinct multigraphs share a carrier type. -/
def QuiverNode : Type u := G.Node

instance instQuiver : Quiver.{u} G.QuiverNode where
  Hom u v := G.ChannelBetween u v

/-- A directed walk of composable channels from `u` to `v` in `G`. -/
inductive Walk (u : G.Node) : G.Node → Type u
  | nil : Walk u u
  | cons {v w : G.Node} (p : Walk u v) (e : G.ChannelBetween v w) : Walk u w

namespace Walk

variable {G}

/-- Number of directed channels traversed by a walk. -/
def length {u : G.Node} : ∀ {v : G.Node}, G.Walk u v → ℕ
  | _, .nil => 0
  | _, .cons p _ => p.length + 1

@[simp]
theorem length_nil {u : G.Node} : (Walk.nil : G.Walk u u).length = 0 :=
  rfl

@[simp]
theorem length_cons {u v w : G.Node} (p : G.Walk u v) (e : G.ChannelBetween v w) :
    (Walk.cons p e).length = p.length + 1 :=
  rfl

/-- A single channel `u → v` viewed as a walk of length `1`. -/
def ofChannel {u v : G.Node} (e : G.ChannelBetween u v) : G.Walk u v :=
  Walk.cons Walk.nil e

@[simp]
theorem length_ofChannel {u v : G.Node} (e : G.ChannelBetween u v) :
    (Walk.ofChannel e).length = 1 :=
  rfl

/-- Concatenation of composable directed walks. -/
def comp {u v : G.Node} : ∀ {w : G.Node}, G.Walk u v → G.Walk v w → G.Walk u w
  | _, p, .nil => p
  | _, p, .cons q e => Walk.cons (p.comp q) e

@[simp]
theorem comp_nil {u v : G.Node} (p : G.Walk u v) : p.comp Walk.nil = p :=
  rfl

@[simp]
theorem comp_cons {u v w x : G.Node} (p : G.Walk u v) (q : G.Walk v w)
    (e : G.ChannelBetween w x) :
    p.comp (Walk.cons q e) = Walk.cons (p.comp q) e :=
  rfl

@[simp]
theorem nil_comp {u : G.Node} : ∀ {v : G.Node} (p : G.Walk u v), Walk.nil.comp p = p
  | _, .nil => rfl
  | _, .cons p e => congrArg (Walk.cons · e) (nil_comp p)

@[simp]
theorem comp_assoc {u v w : G.Node} :
    ∀ {x : G.Node} (p : G.Walk u v) (q : G.Walk v w) (r : G.Walk w x),
      (p.comp q).comp r = p.comp (q.comp r)
  | _, _, _, .nil => rfl
  | _, p, q, .cons r e => congrArg (Walk.cons · e) (comp_assoc p q r)

@[simp]
theorem length_comp {u v : G.Node} (p : G.Walk u v) :
    ∀ {w : G.Node} (q : G.Walk v w), (p.comp q).length = p.length + q.length
  | _, .nil => rfl
  | _, .cons q _ => by simp [length_comp p q, Nat.add_assoc]

theorem eq_of_length_zero {u v : G.Node} (p : G.Walk u v) (hp : p.length = 0) : u = v := by
  cases p with
  | nil => rfl
  | cons _ _ => cases hp

theorem eq_nil_of_length_zero {u : G.Node} (p : G.Walk u u) (hp : p.length = 0) :
    p = Walk.nil := by
  cases p with
  | nil => rfl
  | cons _ _ => cases hp

/-- Convert `G.Walk u v` to a `Quiver.Path` on `G.QuiverNode`. -/
def toQuiverPath {u : G.Node} :
    ∀ {v : G.Node}, G.Walk u v → @Quiver.Path G.QuiverNode G.instQuiver u v
  | _, .nil => .nil
  | _, .cons p e => (toQuiverPath p).cons e

/-- Convert a `Quiver.Path` on `G.QuiverNode` to `G.Walk u v`. -/
def ofQuiverPath {u : G.Node} :
    ∀ {v : G.Node}, @Quiver.Path G.QuiverNode G.instQuiver u v → G.Walk u v
  | _, .nil => .nil
  | _, .cons p e => .cons (ofQuiverPath p) e

/-- Canonical equivalence between `G.Walk u v` and `Quiver.Path` on `G.QuiverNode`. -/
def equivQuiverPath {u v : G.Node} :
    G.Walk u v ≃ @Quiver.Path G.QuiverNode G.instQuiver u v where
  toFun := toQuiverPath
  invFun := ofQuiverPath
  left_inv := fun p ↦ by
    induction p with
    | nil => rfl
    | cons _ e ih => exact congrArg (Walk.cons · e) ih
  right_inv := fun p ↦ by
    induction p with
    | nil => rfl
    | cons _ e ih => exact congrArg (@Quiver.Path.cons G.QuiverNode G.instQuiver _ _ _ · e) ih

end Walk

/-- The type of directed walks in `G` from `u` to `v` of exact length `k`. -/
def WalkOfLength (k : ℕ) (u v : G.Node) : Type u :=
  { p : G.Walk u v // p.length = k }

/-- Walks of length `0` from `u` to `v` correspond bijectively to proofs of `u = v`. -/
def walkOfLengthZeroEquiv (u v : G.Node) :
    G.WalkOfLength 0 u v ≃ PLift (u = v) where
  toFun p := ⟨Walk.eq_of_length_zero p.1 p.2⟩
  invFun h := ⟨h.down ▸ Walk.nil, by cases h.down; rfl⟩
  left_inv := by
    rintro ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => cases hp
  right_inv := by
    rintro ⟨rfl⟩
    rfl

/-- Walks of length `k + 1` from `u` to `w` decompose uniquely into an intermediate node `v`, a walk
of length `k` from `u` to `v`, and a channel `v → w`. -/
def walkOfLengthSuccEquiv (k : ℕ) (u w : G.Node) :
    G.WalkOfLength (k + 1) u w ≃
      Σ v : G.Node, G.WalkOfLength k u v × G.ChannelBetween v w where
  toFun
    | ⟨.cons p e, hp⟩ => ⟨_, ⟨p, Nat.succ.inj hp⟩, e⟩
  invFun
    | ⟨_, ⟨p, hp⟩, e⟩ => ⟨.cons p e, congrArg Nat.succ hp⟩
  left_inv
    | ⟨.cons _ _, _⟩ => rfl
  right_inv
    | ⟨_, ⟨_, _⟩, _⟩ => rfl

instance instFiniteWalkOfLength [Finite G.Node] [Finite G.Channel] :
    ∀ (k : ℕ) (u v : G.Node), Finite (G.WalkOfLength k u v)
  | 0, u, v => Finite.of_equiv _ (G.walkOfLengthZeroEquiv u v).symm
  | k + 1, u, w =>
    haveI : ∀ v, Finite (G.WalkOfLength k u v) := instFiniteWalkOfLength k u
    Finite.of_equiv _ (G.walkOfLengthSuccEquiv k u w).symm

/-- Predicate asserting that both the node set and channel set of `G` are finite. -/
def IsFinite : Prop :=
  Finite G.Node ∧ Finite G.Channel

/-- A homomorphism of directed multigraphs preserving sources and targets. -/
structure Hom (G₁ G₂ : DirectedMultigraph.{u}) : Type u where
  /-- Map on nodes. -/
  nodeMap : G₁.Node → G₂.Node
  /-- Map on channels. -/
  channelMap : G₁.Channel → G₂.Channel
  /-- Preservation of channel sources. -/
  src_comm : ∀ e : G₁.Channel, G₂.src (channelMap e) = nodeMap (G₁.src e)
  /-- Preservation of channel targets. -/
  tgt_comm : ∀ e : G₁.Channel, G₂.tgt (channelMap e) = nodeMap (G₁.tgt e)

/-- An isomorphism `G₁ ≅ G₂` of directed multigraphs: bijections on nodes and channels commuting
with source and target maps. -/
structure Iso (G₁ G₂ : DirectedMultigraph.{u}) : Type u where
  /-- Bijection on nodes. -/
  nodeEquiv : G₁.Node ≃ G₂.Node
  /-- Bijection on channels. -/
  channelEquiv : G₁.Channel ≃ G₂.Channel
  /-- Commutation with source maps. -/
  src_comm : ∀ e : G₁.Channel, G₂.src (channelEquiv e) = nodeEquiv (G₁.src e)
  /-- Commutation with target maps. -/
  tgt_comm : ∀ e : G₁.Channel, G₂.tgt (channelEquiv e) = nodeEquiv (G₁.tgt e)

namespace Iso

variable {G₁ G₂ G₃ : DirectedMultigraph.{u}}

/-- Identity isomorphism of a directed multigraph. -/
def refl (G : DirectedMultigraph.{u}) : Iso G G where
  nodeEquiv := Equiv.refl G.Node
  channelEquiv := Equiv.refl G.Channel
  src_comm _ := rfl
  tgt_comm _ := rfl

/-- Inverse of a directed multigraph isomorphism. -/
def symm (φ : Iso G₁ G₂) : Iso G₂ G₁ where
  nodeEquiv := φ.nodeEquiv.symm
  channelEquiv := φ.channelEquiv.symm
  src_comm e := by
    apply φ.nodeEquiv.injective
    simp [← φ.src_comm]
  tgt_comm e := by
    apply φ.nodeEquiv.injective
    simp [← φ.tgt_comm]

/-- Composition of directed multigraph isomorphisms. -/
def trans (φ : Iso G₁ G₂) (ψ : Iso G₂ G₃) : Iso G₁ G₃ where
  nodeEquiv := φ.nodeEquiv.trans ψ.nodeEquiv
  channelEquiv := φ.channelEquiv.trans ψ.channelEquiv
  src_comm e := by simp [ψ.src_comm, φ.src_comm]
  tgt_comm e := by simp [ψ.tgt_comm, φ.tgt_comm]

/-- Bijection induced by `φ : Iso G₁ G₂` on channels between `u` and `v`. -/
def channelBetweenEquiv (φ : Iso G₁ G₂) (u v : G₁.Node) :
    G₁.ChannelBetween u v ≃ G₂.ChannelBetween (φ.nodeEquiv u) (φ.nodeEquiv v) where
  toFun e := ⟨φ.channelEquiv e.1, by simp [φ.src_comm, e.2.1], by simp [φ.tgt_comm, e.2.2]⟩
  invFun e :=
    ⟨φ.channelEquiv.symm e.1,
      (φ.symm.src_comm e.1).trans (by simp [Iso.symm, e.2.1]),
      (φ.symm.tgt_comm e.1).trans (by simp [Iso.symm, e.2.2])⟩
  left_inv e := Subtype.ext (φ.channelEquiv.left_inv e.1)
  right_inv e := Subtype.ext (φ.channelEquiv.right_inv e.1)

/-- Transport a directed walk along a multigraph isomorphism. -/
def mapWalk (φ : Iso G₁ G₂) {u : G₁.Node} :
    ∀ {v : G₁.Node}, G₁.Walk u v → G₂.Walk (φ.nodeEquiv u) (φ.nodeEquiv v)
  | _, .nil => .nil
  | _, .cons p e => .cons (φ.mapWalk p) (φ.channelBetweenEquiv _ _ e)

@[simp]
theorem length_mapWalk (φ : Iso G₁ G₂) {u v : G₁.Node} (p : G₁.Walk u v) :
    (φ.mapWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [mapWalk, ih]

theorem isFinite_iff (φ : Iso G₁ G₂) : G₁.IsFinite ↔ G₂.IsFinite :=
  ⟨fun ⟨hN, hE⟩ ↦ ⟨@Finite.of_equiv _ _ hN φ.nodeEquiv, @Finite.of_equiv _ _ hE φ.channelEquiv⟩,
   fun ⟨hN, hE⟩ ↦
    ⟨@Finite.of_equiv _ _ hN φ.nodeEquiv.symm, @Finite.of_equiv _ _ hE φ.channelEquiv.symm⟩⟩

end Iso

/-- Reversed directed multigraph obtained by swapping `src` and `tgt` on every channel. -/
abbrev op (G : DirectedMultigraph.{u}) : DirectedMultigraph.{u} where
  Node := G.Node
  Channel := G.Channel
  src := G.tgt
  tgt := G.src

@[simp]
theorem op_op (G : DirectedMultigraph.{u}) : G.op.op = G := rfl

/-- Transport a multigraph isomorphism `φ : Iso G₁ G₂` to an isomorphism `Iso G₁.op G₂.op`. -/
def Iso.op {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) : Iso G₁.op G₂.op where
  nodeEquiv := φ.nodeEquiv
  channelEquiv := φ.channelEquiv
  src_comm := φ.tgt_comm
  tgt_comm := φ.src_comm

/-- Reversing a directed walk `u ⇝ v` in `G` yields a directed walk `v ⇝ u` in `G.op`. -/
def Walk.reverse {G : DirectedMultigraph.{u}} {u : G.Node} :
    ∀ {v : G.Node}, G.Walk u v → G.op.Walk v u
  | _, .nil => .nil
  | _, .cons p e =>
      (Walk.ofChannel (G := G.op) ⟨e.1, e.2.2, e.2.1⟩).comp p.reverse

@[simp]
theorem Walk.length_reverse {G : DirectedMultigraph.{u}} {u v : G.Node} (p : G.Walk u v) :
    p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [Walk.reverse, Walk.length_comp, Walk.length_ofChannel, ih, Walk.length_cons, Nat.add_comm]

/-- Reversal-equivariant isomorphism (`S_n × ℤ₂`): either a direction-preserving isomorphism
`G₁ ≅ G₂` or a direction-reversing isomorphism `G₁ ≅ G₂.op`. -/
abbrev SymIso (G₁ G₂ : DirectedMultigraph.{u}) : Type u :=
  Iso G₁ G₂ ⊕ Iso G₁ G₂.op

namespace SymIso

def refl (G : DirectedMultigraph.{u}) : SymIso G G :=
  Sum.inl (Iso.refl G)

def symm {G₁ G₂ : DirectedMultigraph.{u}} : SymIso G₁ G₂ → SymIso G₂ G₁
  | Sum.inl φ => Sum.inl φ.symm
  | Sum.inr φ => Sum.inr φ.symm.op

def trans {G₁ G₂ G₃ : DirectedMultigraph.{u}} :
    SymIso G₁ G₂ → SymIso G₂ G₃ → SymIso G₁ G₃
  | Sum.inl φ, Sum.inl ψ => Sum.inl (φ.trans ψ)
  | Sum.inl φ, Sum.inr ψ => Sum.inr (φ.trans ψ)
  | Sum.inr φ, Sum.inl ψ => Sum.inr (φ.trans ψ.op)
  | Sum.inr φ, Sum.inr ψ => Sum.inl (φ.trans ψ.op)

def nodeEquiv {G₁ G₂ : DirectedMultigraph.{u}} : SymIso G₁ G₂ → (G₁.Node ≃ G₂.Node)
  | Sum.inl φ => φ.nodeEquiv
  | Sum.inr φ => φ.nodeEquiv

def channelEquiv {G₁ G₂ : DirectedMultigraph.{u}} : SymIso G₁ G₂ → (G₁.Channel ≃ G₂.Channel)
  | Sum.inl φ => φ.channelEquiv
  | Sum.inr φ => φ.channelEquiv

theorem isFinite_iff {G₁ G₂ : DirectedMultigraph.{u}} (φ : SymIso G₁ G₂) :
    G₁.IsFinite ↔ G₂.IsFinite := by
  rcases φ with φ | φ
  · exact φ.isFinite_iff
  · exact φ.isFinite_iff

end SymIso

/-- Equivalence relation of reversal-equivariant (`S_n × ℤ₂`) isomorphism on `DirectedMultigraph`.
-/
instance instSetoid : Setoid DirectedMultigraph.{u} where
  r G₁ G₂ := Nonempty (SymIso G₁ G₂)
  iseqv :=
    { refl := fun G ↦ ⟨SymIso.refl G⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

/-- In the absence of channels, any bijection between node sets is a multigraph isomorphism; nodes
carry no intrinsic distinguishing data beyond existence and cardinality. -/
def edgelessIsoOfNodeEquiv {G₁ G₂ : DirectedMultigraph.{u}}
    [IsEmpty G₁.Channel] [IsEmpty G₂.Channel] (σ : G₁.Node ≃ G₂.Node) :
    Iso G₁ G₂ where
  nodeEquiv := σ
  channelEquiv := Equiv.equivOfIsEmpty G₁.Channel G₂.Channel
  src_comm e := isEmptyElim e
  tgt_comm e := isEmptyElim e

section OrbitQuotient

variable (G : DirectedMultigraph.{u})

/-- Two nodes lie in the same `Aut(G)`-orbit if some automorphism of `G` maps one to the other. -/
def autOrbitSetoid : Setoid G.Node where
  r u v := ∃ φ : Iso G G, φ.nodeEquiv u = v
  iseqv :=
    { refl := fun u ↦ ⟨Iso.refl _, rfl⟩
      symm := fun {u _} ⟨φ, h⟩ ↦ ⟨φ.symm, by rw [← h]; exact φ.nodeEquiv.symm_apply_apply u⟩
      trans := fun ⟨φ, h₁⟩ ⟨ψ, h₂⟩ ↦
        ⟨φ.trans ψ, by change ψ.nodeEquiv (φ.nodeEquiv _) = _; rw [h₁, h₂]⟩ }

/-- The symmetry-reduced orbit-quotient multigraph `G / Aut(G)`, collapsing `Aut(G)`-equivalent
nodes to a single orbit while keeping all channels. -/
abbrev orbitQuotient : DirectedMultigraph.{u} where
  Node := Quotient G.autOrbitSetoid
  Channel := G.Channel
  src e := Quotient.mk G.autOrbitSetoid (G.src e)
  tgt e := Quotient.mk G.autOrbitSetoid (G.tgt e)

/-- Every directed walk in `G` projects to a walk of the same length in `G / Aut(G)`. -/
theorem orbitQuotient_mapWalk {u : G.Node} :
    ∀ {v : G.Node} (p : G.Walk u v),
      ∃ q : G.orbitQuotient.Walk (Quotient.mk G.autOrbitSetoid u)
        (Quotient.mk G.autOrbitSetoid v), q.length = p.length
  | _, .nil => ⟨.nil, rfl⟩
  | _, .cons p e => by
    obtain ⟨q, hq⟩ := orbitQuotient_mapWalk p
    refine ⟨q.cons ⟨e.1, congrArg (Quotient.mk G.autOrbitSetoid) e.2.1,
      congrArg (Quotient.mk G.autOrbitSetoid) e.2.2⟩,
      by simp [Walk.length_cons, hq]⟩

/-- Every directed walk in `G / Aut(G)` lifts to a walk of the same length in `G` starting from
any chosen representative of its initial orbit. -/
theorem orbitQuotient_liftWalk {x : G.orbitQuotient.Node} :
    ∀ {y : G.orbitQuotient.Node} (q : G.orbitQuotient.Walk x y)
      {u : G.Node}, x = Quotient.mk G.autOrbitSetoid u →
      ∃ (v : G.Node) (p : G.Walk u v),
        Quotient.mk G.autOrbitSetoid v = y ∧ p.length = q.length
  | _, .nil, u, hx => ⟨u, .nil, hx.symm, rfl⟩
  | _, .cons q e, u, hx => by
    obtain ⟨m, p, hm, hlen⟩ := orbitQuotient_liftWalk q hx
    have hsrc_eq : Quotient.mk G.autOrbitSetoid (G.src e.1) = Quotient.mk G.autOrbitSetoid m :=
      e.2.1.trans hm.symm
    obtain ⟨φ, hφ⟩ := Quotient.exact hsrc_eq
    let e' : G.ChannelBetween m (φ.nodeEquiv (G.tgt e.1)) :=
      ⟨φ.channelEquiv e.1, by rw [φ.src_comm, hφ], φ.tgt_comm e.1⟩
    refine ⟨φ.nodeEquiv (G.tgt e.1), p.cons e', ?_, ?_⟩
    · have htgt_eq : Quotient.mk G.autOrbitSetoid (φ.nodeEquiv (G.tgt e.1)) =
          Quotient.mk G.autOrbitSetoid (G.tgt e.1) :=
        (@Quotient.sound _ G.autOrbitSetoid _ _ ⟨φ, rfl⟩).symm
      exact htgt_eq.trans e.2.2
    · rw [Walk.length_cons, hlen]
      rfl

end OrbitQuotient

end DirectedMultigraph
