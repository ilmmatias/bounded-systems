module

public import BoundedSystem.BoundedDegree
public import BoundedSystem.Subsystems

/-!
This module derives combinatorial growth laws, height–width trade-offs, light-cone volume bounds,
regional boundary-channel decompositions, and spectral norm sandwiches linking `|N|`, `|E|`,
causal depth, spatial width, and bounded degree:

* `|E| ≤ min dOut dIn * |N|` under `BoundedDegree dOut dIn`, `2 * |E| ≤ μ * |N| * (|N| - 1)` on
  finite acyclic multigraphs with multiplicity `≤ μ`, and `2 * |E| ≤ |N| * (|N| - 1)` on finite
  acyclic simple graphs.
* On any finite acyclic multigraph of causal depth `< d` whose spacelike slices have cardinality
  `≤ w`, `|N| ≤ d * w`, constructed via the canonical causal-rank slice partition.
* Under `BoundedDegree dOut dIn`, `k`-step future/past frontiers and balls satisfy
  `|∂J⁺_k(u)| ≤ dOut^k` and `|J⁺_k(u)| ≤ ∑_{j ≤ k} dOut^j`, saturating at depth `d` when
  `HasBoundedDepth G d`.
* Partitioning `E` into internal, exterior, outgoing-boundary, and incoming-boundary channels, with
  `|∂R| ≤ (dOut + dIn) * |R|`.
* On any finite non-empty bounded-degree multigraph, `|E| / |N| ≤ ‖globalAdj G h‖ ≤ √(dOut * dIn)`.
* Under Axioms 1 and 3, any internal deterministic one-node future extension must attach to an
  `Aut(G)`-invariant parent set, which monotonically preserves non-trivial automorphisms along
  arbitrary finite growth chains, making deterministic symmetry breaking impossible and forcing
  nondeterminism or branching whenever asymmetric structure emerges from a symmetric bounded system.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Finset

universe u

namespace DirectedMultigraph

section EdgeNodeBounds

variable (G : DirectedMultigraph.{u})

/-- A directed multigraph is simple if at most one channel connects any ordered pair `(u, v)`. -/
def IsSimple : Prop :=
  ∀ e₁ e₂ : G.Channel, G.src e₁ = G.src e₂ → G.tgt e₁ = G.tgt e₂ → e₁ = e₂

/-- Uniform upper bound `μ` on parallel channel multiplicity between every ordered pair `(u, v)`. -/
def HasBoundedMultiplicity [Fintype G.Channel] (μ : ℕ) : Prop :=
  ∀ u v : G.Node,
    (letI := Classical.decEq G.Node
     Finset.univ.filter (fun e : G.Channel ↦ G.src e = u ∧ G.tgt e = v)).card ≤ μ

theorem hasBoundedMultiplicity_one_of_isSimple [Fintype G.Channel] (hsimple : G.IsSimple) :
    G.HasBoundedMultiplicity 1 := by
  classical
  intro u v
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  have h1 := (Finset.mem_filter.mp he₁).2
  have h2 := (Finset.mem_filter.mp he₂).2
  exact hsimple e₁ e₂ (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)

/-- Under bounded out-degree `dOut`, `|E| ≤ dOut * |N|`. -/
theorem card_channel_le_dOut_mul_card_node [Fintype G.Node] [Fintype G.Channel]
    {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    Fintype.card G.Channel ≤ dOut * Fintype.card G.Node := by
  classical
  have hpart : Fintype.card G.Channel = ∑ u : G.Node, (h.outEdges u).card := by
    have hfib : (Finset.univ : Finset G.Channel).card =
        ∑ u : G.Node, (Finset.univ.filter (fun e : G.Channel ↦ G.src e = u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e _ ↦ Finset.mem_univ (G.src e))
    rw [Finset.card_univ] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    ext e
    simp [h.mem_outEdges]
  calc
    Fintype.card G.Channel
      = ∑ u : G.Node, (h.outEdges u).card := hpart
    _ ≤ ∑ _u : G.Node, dOut := Finset.sum_le_sum fun u _ ↦ h.card_outEdges_le u
    _ = Fintype.card G.Node * dOut := by simp
    _ = dOut * Fintype.card G.Node := Nat.mul_comm _ _

/-- Under bounded in-degree `dIn`, `|E| ≤ dIn * |N|`. -/
theorem card_channel_le_dIn_mul_card_node [Fintype G.Node] [Fintype G.Channel]
    {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    Fintype.card G.Channel ≤ dIn * Fintype.card G.Node := by
  classical
  have hpart : Fintype.card G.Channel = ∑ v : G.Node, (h.inEdges v).card := by
    have hfib : (Finset.univ : Finset G.Channel).card =
        ∑ v : G.Node, (Finset.univ.filter (fun e : G.Channel ↦ G.tgt e = v)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e _ ↦ Finset.mem_univ (G.tgt e))
    rw [Finset.card_univ] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    ext e
    simp [h.mem_inEdges]
  calc
    Fintype.card G.Channel
      = ∑ v : G.Node, (h.inEdges v).card := hpart
    _ ≤ ∑ _v : G.Node, dIn := Finset.sum_le_sum fun v _ ↦ h.card_inEdges_le v
    _ = Fintype.card G.Node * dIn := by simp
    _ = dIn * Fintype.card G.Node := Nat.mul_comm _ _

/-- Combined bounded-degree edge bound: `|E| ≤ min dOut dIn * |N|`. -/
theorem card_channel_le_min_degree_mul_card_node [Fintype G.Node] [Fintype G.Channel]
    {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    Fintype.card G.Channel ≤ min dOut dIn * Fintype.card G.Node := by
  rcases le_total dOut dIn with hle | hle
  · rw [min_eq_left hle]
    exact G.card_channel_le_dOut_mul_card_node h
  · rw [min_eq_right hle]
    exact G.card_channel_le_dIn_mul_card_node h

end EdgeNodeBounds

section LightConeVolumeGrowth

variable (G : DirectedMultigraph.{u})

/-- One-step causal future expansion of a finite node set `S` under `BoundedDegree`. -/
noncomputable def futureStep {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (S : Finset G.Node) : Finset G.Node :=
  letI := Classical.decEq G.Node
  S.biUnion fun u ↦ (h.outEdges u).image G.tgt

/-- Nodes reachable by a directed walk of length `k`. -/
noncomputable def futureFrontier {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (u : G.Node) : ℕ → Finset G.Node
  | 0 => {u}
  | k + 1 => G.futureStep h (futureFrontier h u k)

/-- Nodes reachable by a directed walk of length `≤ k`. -/
noncomputable def futureBall {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (u : G.Node) (k : ℕ) : Finset G.Node :=
  letI := Classical.decEq G.Node
  (Finset.range (k + 1)).biUnion (G.futureFrontier h u)

/-- One-step causal past expansion of a finite node set `S` under `BoundedDegree`. -/
noncomputable def pastStep {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (S : Finset G.Node) : Finset G.Node :=
  letI := Classical.decEq G.Node
  S.biUnion fun v ↦ (h.inEdges v).image G.src

/-- Nodes from which `v` is reachable by a directed walk
of length `k`. -/
noncomputable def pastFrontier {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (v : G.Node) : ℕ → Finset G.Node
  | 0 => {v}
  | k + 1 => G.pastStep h (pastFrontier h v k)

/-- Nodes from which `v` is reachable by a directed walk of length `≤ k`. -/
noncomputable def pastBall {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (v : G.Node) (k : ℕ) : Finset G.Node :=
  letI := Classical.decEq G.Node
  (Finset.range (k + 1)).biUnion (G.pastFrontier h v)

theorem card_futureStep_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) (S : Finset G.Node) :
    (G.futureStep h S).card ≤ dOut * S.card := by
  classical
  calc
    (G.futureStep h S).card
      ≤ ∑ u ∈ S, ((h.outEdges u).image G.tgt).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, dOut :=
        Finset.sum_le_sum fun u _ ↦ (Finset.card_image_le).trans (h.card_outEdges_le u)
    _ = S.card * dOut := by simp
    _ = dOut * S.card := Nat.mul_comm _ _

theorem card_futureFrontier_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (u : G.Node) : ∀ k : ℕ, (G.futureFrontier h u k).card ≤ dOut ^ k
  | 0 => by simp [futureFrontier]
  | k + 1 => by
    calc
      (G.futureFrontier h u (k + 1)).card
        = (G.futureStep h (G.futureFrontier h u k)).card := rfl
      _ ≤ dOut * (G.futureFrontier h u k).card := G.card_futureStep_le h _
      _ ≤ dOut * dOut ^ k := Nat.mul_le_mul_left dOut (card_futureFrontier_le h u k)
      _ = dOut ^ (k + 1) := by rw [pow_succ']

/-- Exponential light-cone volume upper bound: `|J⁺_k(u)| ≤ ∑_{j ≤ k} dOut^j`. -/
theorem card_futureBall_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (u : G.Node) (k : ℕ) :
    (G.futureBall h u k).card ≤ ∑ j ∈ Finset.range (k + 1), dOut ^ j := by
  classical
  exact Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun j _ ↦ G.card_futureFrontier_le h u j)

theorem card_pastStep_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) (S : Finset G.Node) :
    (G.pastStep h S).card ≤ dIn * S.card := by
  classical
  calc
    (G.pastStep h S).card
      ≤ ∑ v ∈ S, ((h.inEdges v).image G.src).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, dIn :=
        Finset.sum_le_sum fun v _ ↦ (Finset.card_image_le).trans (h.card_inEdges_le v)
    _ = S.card * dIn := by simp
    _ = dIn * S.card := Nat.mul_comm _ _

theorem card_pastFrontier_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (v : G.Node) : ∀ k : ℕ, (G.pastFrontier h v k).card ≤ dIn ^ k
  | 0 => by simp [pastFrontier]
  | k + 1 => by
    calc
      (G.pastFrontier h v (k + 1)).card
        = (G.pastStep h (G.pastFrontier h v k)).card := rfl
      _ ≤ dIn * (G.pastFrontier h v k).card := G.card_pastStep_le h _
      _ ≤ dIn * dIn ^ k := Nat.mul_le_mul_left dIn (card_pastFrontier_le h v k)
      _ = dIn ^ (k + 1) := by rw [pow_succ']

/-- Exponential past light-cone volume upper bound: `|J⁻_k(v)| ≤ ∑_{j ≤ k} dIn^j`. -/
theorem card_pastBall_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (v : G.Node) (k : ℕ) :
    (G.pastBall h v k).card ≤ ∑ j ∈ Finset.range (k + 1), dIn ^ j := by
  classical
  exact Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun j _ ↦ G.card_pastFrontier_le h v j)

/-- Exact walk characterization of `futureFrontier`: `v ∈ futureFrontier u k` iff there exists a
directed walk from `u` to `v` of length `k`. -/
theorem mem_futureFrontier_iff_exists_walk {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (u : G.Node) :
    ∀ (k : ℕ) (v : G.Node),
      v ∈ G.futureFrontier h u k ↔ ∃ p : G.Walk u v, p.length = k
  | 0, v => by
    simp only [futureFrontier, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨.nil, rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp [Walk.length_cons] at hp
  | k + 1, v => by
    classical
    simp only [futureFrontier, futureStep, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, e, he, rfl⟩
      obtain ⟨p, hp⟩ := (mem_futureFrontier_iff_exists_walk h u k m).mp hm
      have hsrc : G.src e = m := (h.mem_outEdges m e).mp he
      exact ⟨p.cons ⟨e, hsrc, rfl⟩, by simp [Walk.length_cons, hp]⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons q e =>
        have hq : q.length = k := by
          simp only [Walk.length_cons] at hp
          omega
        refine ⟨_, (mem_futureFrontier_iff_exists_walk h u k _).mpr ⟨q, hq⟩, e.1,
          (h.mem_outEdges _ e.1).mpr e.2.1, e.2.2⟩

/-- Exact walk characterization of `futureBall`: `v ∈ futureBall u k` iff there exists a directed
walk from `u` to `v` of length `≤ k`. -/
theorem mem_futureBall_iff_exists_walk_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (u v : G.Node) (k : ℕ) :
    v ∈ G.futureBall h u k ↔ ∃ p : G.Walk u v, p.length ≤ k := by
  classical
  simp only [futureBall, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hv⟩
    obtain ⟨p, hp⟩ := (G.mem_futureFrontier_iff_exists_walk h u j v).mp hv
    exact ⟨p, by omega⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.length, by omega,
      (G.mem_futureFrontier_iff_exists_walk h u p.length v).mpr ⟨p, rfl⟩⟩

end LightConeVolumeGrowth

section RegionalChannelPartition

variable (G : DirectedMultigraph.{u})

/-- Channels with both endpoints inside `R`. -/
noncomputable def internalChannels [Fintype G.Channel] (R : Set G.Node) : Finset G.Channel :=
  letI := Classical.decPred (· ∈ R)
  Finset.univ.filter fun e ↦ G.src e ∈ R ∧ G.tgt e ∈ R

/-- Channels with both endpoints outside `R`. -/
noncomputable def exteriorChannels [Fintype G.Channel] (R : Set G.Node) : Finset G.Channel :=
  letI := Classical.decPred (· ∈ R)
  Finset.univ.filter fun e ↦ G.src e ∉ R ∧ G.tgt e ∉ R

/-- Outgoing boundary channels crossing from `R` into `Rᶜ`. -/
noncomputable def outgoingBoundaryChannels [Fintype G.Channel] (R : Set G.Node) :
    Finset G.Channel :=
  letI := Classical.decPred (· ∈ R)
  Finset.univ.filter fun e ↦ G.src e ∈ R ∧ G.tgt e ∉ R

/-- Incoming boundary channels crossing from `Rᶜ` into `R`. -/
noncomputable def incomingBoundaryChannels [Fintype G.Channel] (R : Set G.Node) :
    Finset G.Channel :=
  letI := Classical.decPred (· ∈ R)
  Finset.univ.filter fun e ↦ G.src e ∉ R ∧ G.tgt e ∈ R

/-- All boundary channels crossing between `R` and `Rᶜ` in either direction. -/
noncomputable def boundaryChannels [Fintype G.Channel] (R : Set G.Node) : Finset G.Channel :=
  letI := Classical.decEq G.Channel
  G.outgoingBoundaryChannels R ∪ G.incomingBoundaryChannels R

theorem disjoint_outgoing_incoming_boundaryChannels [Fintype G.Channel] (R : Set G.Node) :
    Disjoint (G.outgoingBoundaryChannels R) (G.incomingBoundaryChannels R) := by
  classical
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [outgoingBoundaryChannels, incomingBoundaryChannels, Finset.mem_filter] at h1 h2
  exact h2.2.1 h1.2.1

theorem card_boundaryChannels_eq [Fintype G.Channel] (R : Set G.Node) :
    (G.boundaryChannels R).card =
      (G.outgoingBoundaryChannels R).card + (G.incomingBoundaryChannels R).card := by
  classical
  exact Finset.card_union_of_disjoint (G.disjoint_outgoing_incoming_boundaryChannels R)

/-- Exact four-way channel partition for any region `R`:
`|E| = |E_int(R)| + |E_ext(R)| + |∂⁺R| + |∂⁻R|`. -/
theorem card_channel_eq_partition [Fintype G.Channel] (R : Set G.Node) :
    Fintype.card G.Channel =
      (G.internalChannels R).card + (G.exteriorChannels R).card +
        (G.outgoingBoundaryChannels R).card + (G.incomingBoundaryChannels R).card := by
  classical
  have hdisj_ie : Disjoint (G.internalChannels R) (G.exteriorChannels R) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [internalChannels, exteriorChannels, Finset.mem_filter] at h1 h2
    exact h2.2.1 h1.2.1
  have hdisj_b :
      Disjoint (G.internalChannels R ∪ G.exteriorChannels R) (G.boundaryChannels R) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_union, internalChannels, exteriorChannels, boundaryChannels,
      outgoingBoundaryChannels, incomingBoundaryChannels, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hs, ht⟩ | ⟨_, hs, ht⟩
    · rcases h2 with ⟨_, _, hnt⟩ | ⟨_, hns, _⟩
      · exact hnt ht
      · exact hns hs
    · rcases h2 with ⟨_, hs', _⟩ | ⟨_, _, ht'⟩
      · exact hs hs'
      · exact ht ht'
  have hunion :
      (G.internalChannels R ∪ G.exteriorChannels R) ∪ G.boundaryChannels R = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, internalChannels, exteriorChannels,
      boundaryChannels, outgoingBoundaryChannels, incomingBoundaryChannels, Finset.mem_filter,
      true_and]
    by_cases hs : G.src e ∈ R <;> by_cases ht : G.tgt e ∈ R <;> simp [hs, ht]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj_b, Finset.card_union_of_disjoint hdisj_ie,
    G.card_boundaryChannels_eq R, Finset.card_univ] at hcard
  omega

/-- On a channel-finite graph, `R` is a closed subsystem if and only if
`boundaryChannels G R = ∅`. -/
theorem isClosedSubsystem_iff_boundaryChannels_empty [Fintype G.Channel] (R : Set G.Node) :
    G.IsClosedSubsystem R ↔ G.boundaryChannels R = ∅ := by
  classical
  rw [G.isClosedSubsystem_iff_not_hasBoundaryChannel, Finset.eq_empty_iff_forall_notMem]
  simp only [HasBoundaryChannel, not_exists, boundaryChannels, outgoingBoundaryChannels,
    incomingBoundaryChannels, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Bounded-degree boundary-channel growth bound: for any finite node region `S`,
`|∂⁺S| ≤ dOut * |S|`, `|∂⁻S| ≤ dIn * |S|`, and `|∂S| ≤ (dOut + dIn) * |S|`. -/
theorem card_boundaryChannels_le [Fintype G.Channel] {dOut dIn : ℕ}
    (h : G.BoundedDegree dOut dIn) (S : Finset G.Node) :
    (G.boundaryChannels (S : Set G.Node)).card ≤ (dOut + dIn) * S.card := by
  classical
  have hout : (G.outgoingBoundaryChannels (S : Set G.Node)).card ≤ dOut * S.card := by
    have hsub : G.outgoingBoundaryChannels (S : Set G.Node) ⊆ S.biUnion h.outEdges := by
      intro e he
      simp only [outgoingBoundaryChannels, Finset.mem_filter, Finset.mem_coe] at he
      exact Finset.mem_biUnion.mpr ⟨G.src e, he.2.1, (h.mem_outEdges _ e).mpr rfl⟩
    calc
      (G.outgoingBoundaryChannels (S : Set G.Node)).card
        ≤ (S.biUnion h.outEdges).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ S, (h.outEdges u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S, dOut := Finset.sum_le_sum fun u _ ↦ h.card_outEdges_le u
      _ = dOut * S.card := by simp [Nat.mul_comm]
  have hin : (G.incomingBoundaryChannels (S : Set G.Node)).card ≤ dIn * S.card := by
    have hsub : G.incomingBoundaryChannels (S : Set G.Node) ⊆ S.biUnion h.inEdges := by
      intro e he
      simp only [incomingBoundaryChannels, Finset.mem_filter, Finset.mem_coe] at he
      exact Finset.mem_biUnion.mpr ⟨G.tgt e, he.2.2, (h.mem_inEdges _ e).mpr rfl⟩
    calc
      (G.incomingBoundaryChannels (S : Set G.Node)).card
        ≤ (S.biUnion h.inEdges).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ S, (h.inEdges v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, dIn := Finset.sum_le_sum fun v _ ↦ h.card_inEdges_le v
      _ = dIn * S.card := by simp [Nat.mul_comm]
  rw [G.card_boundaryChannels_eq, Nat.add_mul]
  exact Nat.add_le_add hout hin

end RegionalChannelPartition

section SpectralNormSandwich

variable (G : DirectedMultigraph.{u})

/-- Average-degree Rayleigh lower bound: on any finite non-empty bounded-degree multigraph,
`|E| / |N| ≤ ‖globalAdj G h‖`. -/
theorem avg_degree_le_norm_globalAdj [Fintype G.Node] [Nonempty G.Node] [Fintype G.Channel]
    {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    (Fintype.card G.Channel : ℝ) / (Fintype.card G.Node : ℝ) ≤ ‖G.globalAdj h‖ := by
  classical
  let uVec : G.NodeHilbert := ∑ u : G.Node, G.nodeKet u
  have huVec_apply : ∀ v : G.Node, uVec v = 1 := by
    intro v
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single v]
    · simp [nodeKet_apply]
    · intro u _ huv
      simp [nodeKet_apply, Ne.symm huv]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim
  have hnorm_sq : ‖uVec‖ ^ 2 = (Fintype.card G.Node : ℝ) := by
    have hinner : ⟪uVec, uVec⟫_ℂ = (‖uVec‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K uVec
    rw [← Complex.ofReal_inj, Complex.ofReal_pow, ← hinner]
    simp only [uVec, sum_inner, inner_sum]
    have hdiag : ∀ v : G.Node, ∑ u : G.Node, ⟪G.nodeKet u, G.nodeKet v⟫_ℂ = 1 := by
      intro v
      rw [Finset.sum_eq_single v]
      · exact G.inner_nodeKet_self v
      · intro u _ huv
        exact G.inner_nodeKet_of_ne huv
      · intro hv
        exact (hv (Finset.mem_univ v)).elim
    simp [hdiag]
  have hrayleigh : ⟪uVec, G.globalAdj h uVec⟫_ℂ = (Fintype.card G.Channel : ℂ) := by
    rw [G.globalAdj_eq_sum_channelOp h, sum_apply, inner_sum]
    have hterm : ∀ e : G.Channel, ⟪uVec, G.channelOp e uVec⟫_ℂ = 1 := by
      intro e
      rw [channelOp, nodeMatrixUnit_apply, huVec_apply, one_smul, inner_nodeKet_right,
        huVec_apply, star_one]
    simp [hterm]
  have hcs : (Fintype.card G.Channel : ℝ) ≤ ‖G.globalAdj h‖ * (Fintype.card G.Node : ℝ) := by
    have h1 : (Fintype.card G.Channel : ℝ) = ‖⟪uVec, G.globalAdj h uVec⟫_ℂ‖ := by
      rw [hrayleigh, Complex.norm_natCast]
    calc
      (Fintype.card G.Channel : ℝ)
        = ‖⟪uVec, G.globalAdj h uVec⟫_ℂ‖ := h1
      _ ≤ ‖uVec‖ * ‖G.globalAdj h uVec‖ := norm_inner_le_norm uVec (G.globalAdj h uVec)
      _ ≤ ‖uVec‖ * (‖G.globalAdj h‖ * ‖uVec‖) :=
          mul_le_mul_of_nonneg_left ((G.globalAdj h).le_opNorm uVec) (norm_nonneg uVec)
      _ = ‖G.globalAdj h‖ * (‖uVec‖ ^ 2) := by ring
      _ = ‖G.globalAdj h‖ * (Fintype.card G.Node : ℝ) := by rw [hnorm_sq]
  have hNpos : (0 : ℝ) < (Fintype.card G.Node : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact (div_le_iff₀ hNpos).mpr hcs

/-- Combined operator-norm sandwich: `|E| / |N| ≤ ‖globalAdj G h‖ ≤ √(dOut * dIn)`. -/
theorem norm_globalAdj_sandwich [Fintype G.Node] [Nonempty G.Node] [Fintype G.Channel]
    {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    (Fintype.card G.Channel : ℝ) / (Fintype.card G.Node : ℝ) ≤ ‖G.globalAdj h‖ ∧
      ‖G.globalAdj h‖ ≤ Real.sqrt ((dOut : ℝ) * (dIn : ℝ)) :=
  ⟨G.avg_degree_le_norm_globalAdj h, G.norm_globalAdj_le h⟩

end SpectralNormSandwich

end DirectedMultigraph

namespace AcyclicMultigraph

section AcyclicEdgeGrowth

variable (G : AcyclicMultigraph.{u})

private theorem two_mul_card_strictUpperPairs (n : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card = n * (n - 1) := by
  let Slt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  change 2 * Slt.card = n * (n - 1)
  let Sgt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  let Seq : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hswap : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      exact Prod.swap_injective heq
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact hp
  have hdiag : Seq.card = n := by
    have hbij : Seq.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext heq (hp₁.symm.trans (heq.trans hp₂))
      · intro i _
        exact ⟨(i, i), by simp [Seq], rfl⟩
    simpa using hbij
  have hd1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_union, Slt, Sgt, Seq, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩
    · exact ne_of_lt hlt h2.2
    · exact ne_of_gt hgt h2.2
  have hunion : (Slt ∪ Sgt) ∪ Seq = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Slt, Sgt, Seq, Finset.mem_filter,
      true_and]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hswap, hdiag,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

/-- Quadratic edge upper bound on finite acyclic multigraphs with multiplicity `≤ μ`:
`2 * |E| ≤ μ * |N| * (|N| - 1)`. -/
theorem two_mul_card_channel_le_of_boundedMultiplicity [Fintype G.Node] [Fintype G.Channel]
    {μ : ℕ} (hμ : G.toDirectedMultigraph.HasBoundedMultiplicity μ) :
    2 * Fintype.card G.Channel ≤ μ * (Fintype.card G.Node * (Fintype.card G.Node - 1)) := by
  classical
  set n := Fintype.card G.Node
  have hcard : Nat.card G.Node = n := by rw [Nat.card_eq_fintype_card]
  obtain ⟨ℓ, hℓ⟩ := G.exists_topological_labeling hcard
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let f : G.Channel → Fin n × Fin n := fun e ↦ (ℓ.symm (G.src e), ℓ.symm (G.tgt e))
  have hmaps : ∀ e ∈ (Finset.univ : Finset G.Channel), f e ∈ S := by
    intro e _
    simp only [S, f, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hℓ _ _ ⟨⟨e, (Equiv.apply_symm_apply _ _).symm, (Equiv.apply_symm_apply _ _).symm⟩⟩
  have hfib : (Finset.univ : Finset G.Channel).card =
      ∑ p ∈ S, (Finset.univ.filter (fun e : G.Channel ↦ f e = p)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hE_le : Fintype.card G.Channel ≤ μ * S.card := by
    rw [← Finset.card_univ, hfib]
    calc
      ∑ p ∈ S, (Finset.univ.filter (fun e : G.Channel ↦ f e = p)).card
        ≤ ∑ _p ∈ S, μ := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hset : Finset.univ.filter (fun e : G.Channel ↦ f e = p) =
              Finset.univ.filter (fun e : G.Channel ↦ G.src e = ℓ p.1 ∧ G.tgt e = ℓ p.2) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.ext_iff]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(Equiv.symm_apply_eq ℓ).mp h1, (Equiv.symm_apply_eq ℓ).mp h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨(Equiv.symm_apply_eq ℓ).mpr h1, (Equiv.symm_apply_eq ℓ).mpr h2⟩⟩
          rw [hset]
          exact hμ (ℓ p.1) (ℓ p.2)
      _ = S.card * μ := by simp
      _ = μ * S.card := Nat.mul_comm _ _
  calc
    2 * Fintype.card G.Channel
      ≤ 2 * (μ * S.card) := Nat.mul_le_mul_left 2 hE_le
    _ = μ * (2 * S.card) := by ring
    _ = μ * (n * (n - 1)) := by rw [two_mul_card_strictUpperPairs n]

/-- Sharp quadratic edge bound on finite acyclic simple graphs: `2 * |E| ≤ |N| * (|N| - 1)`. -/
theorem two_mul_card_channel_le_of_isSimple [Fintype G.Node] [Fintype G.Channel]
    (hsimple : G.toDirectedMultigraph.IsSimple) :
    2 * Fintype.card G.Channel ≤ Fintype.card G.Node * (Fintype.card G.Node - 1) := by
  simpa using G.two_mul_card_channel_le_of_boundedMultiplicity
    (G.toDirectedMultigraph.hasBoundedMultiplicity_one_of_isSimple hsimple)

end AcyclicEdgeGrowth

section MirskyHeightWidth

variable (G : AcyclicMultigraph.{u})

/-- The maximum length of any directed walk ending at `v`. -/
noncomputable def causalRank {d : ℕ} (_hd : G.HasBoundedDepth d) (v : G.Node) : ℕ :=
  sSup { k : ℕ | ∃ (u : G.Node) (p : G.Walk u v), p.length = k }

theorem causalRank_mem {d : ℕ} (hd : G.HasBoundedDepth d) (v : G.Node) :
    ∃ (u : G.Node) (p : G.Walk u v), p.length = G.causalRank hd v := by
  let S : Set ℕ := { k : ℕ | ∃ (u : G.Node) (p : G.Walk u v), p.length = k }
  have hne : S.Nonempty := ⟨0, v, .nil, rfl⟩
  have hbdd : BddAbove S := ⟨d, by rintro k ⟨u, p, rfl⟩; exact le_of_lt (hd u v p)⟩
  exact Nat.sSup_mem hne hbdd

theorem walk_length_le_causalRank {d : ℕ} (hd : G.HasBoundedDepth d)
    {u v : G.Node} (p : G.Walk u v) : p.length ≤ G.causalRank hd v := by
  let S : Set ℕ := { k : ℕ | ∃ (a : G.Node) (q : G.Walk a v), q.length = k }
  have hbdd : BddAbove S := ⟨d, by rintro k ⟨a, q, rfl⟩; exact le_of_lt (hd a v q)⟩
  exact le_csSup hbdd ⟨u, p, rfl⟩

theorem causalRank_lt {d : ℕ} (hd : G.HasBoundedDepth d) (v : G.Node) :
    G.causalRank hd v < d := by
  obtain ⟨u, p, hp⟩ := G.causalRank_mem hd v
  rw [← hp]
  exact hd u v p

/-- Causal rank is strictly monotone along the causal partial order. -/
theorem causalRank_lt_of_causal_lt {d : ℕ} (hd : G.HasBoundedDepth d)
    {u v : G.Node} (hlt : G.toCausalNode u < G.toCausalNode v) :
    G.causalRank hd u < G.causalRank hd v := by
  obtain ⟨a, p, hp⟩ := G.causalRank_mem hd u
  have hle : G.toCausalNode u ≤ G.toCausalNode v := hlt.le
  have hne : u ≠ v := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  obtain ⟨q⟩ := hle
  dsimp [toCausalNode] at q
  have hq_pos : 0 < q.length := by
    cases q with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp [DirectedMultigraph.Walk.length_cons]
  have hle_rank := G.walk_length_le_causalRank hd (p.comp q)
  rw [DirectedMultigraph.Walk.length_comp, hp] at hle_rank
  omega

/-- Every level set `{ v | causalRank hd v = k }` is a spacelike slice (antichain). -/
theorem isSpacelikeSlice_causalRank_level {d : ℕ} (hd : G.HasBoundedDepth d) (k : ℕ) :
    G.IsSpacelikeSlice { v : G.Node | G.causalRank hd v = k } := by
  intro u hu v hv huv
  constructor
  · intro hle
    have hlt : G.toCausalNode u < G.toCausalNode v :=
      lt_of_le_of_ne hle (fun heq ↦ huv (G.toCausalNode.injective heq))
    have hr := G.causalRank_lt_of_causal_lt hd hlt
    rw [hu, hv] at hr
    exact lt_irrefl k hr
  · intro hle
    have hlt : G.toCausalNode v < G.toCausalNode u :=
      lt_of_le_of_ne hle (fun heq ↦ huv (G.toCausalNode.injective heq).symm)
    have hr := G.causalRank_lt_of_causal_lt hd hlt
    rw [hu, hv] at hr
    exact lt_irrefl k hr

/-- If `G` has causal depth `< d` and every finite spacelike slice has cardinality `≤ w`, then
`|N| ≤ d * w`. -/
theorem card_node_le_depth_mul_width [Fintype G.Node] {d w : ℕ}
    (hd : G.HasBoundedDepth d)
    (hw : ∀ S : Finset G.Node, G.IsSpacelikeSlice (S : Set G.Node) → S.card ≤ w) :
    Fintype.card G.Node ≤ d * w := by
  classical
  let level : ℕ → Finset G.Node := fun k ↦ Finset.univ.filter fun v ↦ G.causalRank hd v = k
  have hcover : (Finset.univ : Finset G.Node) = (Finset.range d).biUnion level := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, level, Finset.mem_filter,
      true_and, true_iff]
    exact ⟨G.causalRank hd v, G.causalRank_lt hd v, rfl⟩
  calc
    Fintype.card G.Node
      = (Finset.univ : Finset G.Node).card := (Finset.card_univ).symm
    _ = ((Finset.range d).biUnion level).card := by rw [hcover]
    _ ≤ ∑ k ∈ Finset.range d, (level k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range d, w := by
        refine Finset.sum_le_sum fun k _ ↦ hw (level k) ?_
        intro u hu v hv huv
        simp only [Finset.mem_coe, level, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact G.isSpacelikeSlice_causalRank_level hd k hu hv huv
    _ = d * w := by simp

/-- Under bounded depth `d`, every `k`-step future frontier with `k ≥ d` is empty. -/
theorem futureFrontier_eq_empty_of_hasBoundedDepth {dOut dIn d k : ℕ}
    (h : G.toDirectedMultigraph.BoundedDegree dOut dIn)
    (hd : G.HasBoundedDepth d) (hk : d ≤ k) (u : G.Node) :
    G.toDirectedMultigraph.futureFrontier h u k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨p, hp⟩ := (G.toDirectedMultigraph.mem_futureFrontier_iff_exists_walk h u k v).mp hv
  have hlt := hd u v p
  omega

end MirskyHeightWidth

section GrowthDeterminismNoGo

variable (G : AcyclicMultigraph.{u})

/-- Underlying directed multigraph of a one-node future extension of `G`, adjoining a fresh node
`none` with one directed channel `some u → none` from each parent `u ∈ P`. -/
def futureExtendGraph (P : Set G.Node) : DirectedMultigraph.{u} where
  Node := Option G.Node
  Channel := G.Channel ⊕ P
  src
    | Sum.inl e => some (G.src e)
    | Sum.inr u => some u.1
  tgt
    | Sum.inl e => some (G.tgt e)
    | Sum.inr _ => none

private theorem futureExtendGraph_walk_from_none_length (P : Set G.Node) :
    ∀ {y : Option G.Node} (p : (G.futureExtendGraph P).Walk none y),
      y = none ∧ p.length = 0
  | _, .nil => ⟨rfl, rfl⟩
  | _, .cons q e => by
    have ⟨hm, _⟩ := futureExtendGraph_walk_from_none_length P q
    have hsrc : (G.futureExtendGraph P).src e.1 = none := hm ▸ e.2.1
    rcases e with ⟨c | u, _, _⟩ <;> simp [futureExtendGraph] at hsrc

private theorem futureExtendGraph_liftWalk_some (P : Set G.Node) {u : G.Node} :
    ∀ {y : Option G.Node} (p : (G.futureExtendGraph P).Walk (some u) y)
      {v : G.Node}, y = some v →
      ∃ q : G.Walk u v, q.length = p.length
  | _, .nil, _, hy => by
    cases hy
    exact ⟨.nil, rfl⟩
  | _, .cons p e, v, hy => by
    rcases e with ⟨c | a, hsrc, htgt⟩
    · have htv : G.tgt c = v := Option.some.inj (htgt.trans hy)
      have ⟨q, hq⟩ := futureExtendGraph_liftWalk_some P p hsrc.symm
      exact ⟨q.cons ⟨c, rfl, htv⟩, by rw [DirectedMultigraph.Walk.length_cons, hq]; rfl⟩
    · exfalso
      have hnone : (none : Option G.Node) = some v := htgt.trans hy
      cases hnone

/-- Adjoining a fresh future node `none` with incoming channels from any parent subset `P ⊆ G.Node`
preserves acyclicity (Axiom 5) and yields an `AcyclicMultigraph` whenever the extended orbit
quotient remains acyclic. -/
def futureExtend (P : Set G.Node)
    (horb : (G.futureExtendGraph P).orbitQuotient.IsAcyclic) : AcyclicMultigraph.{u} where
  toDirectedMultigraph := G.futureExtendGraph P
  acyclic := by
    intro x p
    cases x with
    | none => exact (G.futureExtendGraph_walk_from_none_length P p).2
    | some u =>
      obtain ⟨q, hq⟩ := G.futureExtendGraph_liftWalk_some P p rfl
      rw [← hq]
      exact G.acyclic u q
  orbit_acyclic := horb

/-- For any channel-finite acyclic multigraph `G` with at least one node `u₀`, attaching a new
future node with `0` incoming channels vs. `1` incoming channel yields non-isomorphic directed
multigraphs. -/
theorem futureExtend_empty_not_iso_singleton [Finite G.Channel] (u₀ : G.Node) :
    IsEmpty (DirectedMultigraph.Iso (G.futureExtendGraph ∅) (G.futureExtendGraph {u₀})) := by
  let _ := Fintype.ofFinite G.Channel
  refine ⟨fun φ ↦ ?_⟩
  have hcard : Fintype.card (G.Channel ⊕ (∅ : Set G.Node)) =
      Fintype.card (G.Channel ⊕ ({u₀} : Set G.Node)) :=
    Fintype.card_congr φ.channelEquiv
  simp only [Fintype.card_sum, Fintype.card_eq_zero, Fintype.card_unique] at hcard
  omega

/-- A parent subset `P ⊆ G.Node` is internally determined (respecting Axioms 1 and 3) if it is
invariant under every automorphism `φ ∈ Aut(G)`. -/
def IsAutInvariantSubset (P : Set G.Node) : Prop :=
  ∀ (φ : Iso G G) (u : G.Node), φ.nodeEquiv u ∈ P ↔ u ∈ P

/-- If an automorphism `φ : Iso G G` moves a node `u` (`φ u ≠ u`), no deterministic internal rule
can attach a new node exclusively to `{u}`. -/
theorem not_isAutInvariantSubset_singleton_of_moved {φ : Iso G G} {u : G.Node}
    (hmove : φ.nodeEquiv u ≠ u) : ¬ G.IsAutInvariantSubset {u} := by
  intro hinv
  have hmem : φ.nodeEquiv u ∈ ({u} : Set G.Node) := (hinv φ u).mpr rfl
  exact hmove hmem

/-- Canonical lifting of any automorphism `φ : Iso G G` to an `Aut(G)`-invariant one-node future
extension `G.futureExtendGraph P`, fixing the new node `none`. -/
def Iso.extendFuture {G : AcyclicMultigraph.{u}} {P : Set G.Node}
    (φ : Iso G G) (hP : G.IsAutInvariantSubset P) :
    DirectedMultigraph.Iso (G.futureExtendGraph P) (G.futureExtendGraph P) where
  nodeEquiv := Equiv.optionCongr φ.nodeEquiv
  channelEquiv := Equiv.sumCongr φ.channelEquiv
    { toFun := fun u ↦ ⟨φ.nodeEquiv u.1, (hP φ u.1).mpr u.2⟩
      invFun := fun v ↦ ⟨φ.nodeEquiv.symm v.1,
        (hP φ (φ.nodeEquiv.symm v.1)).mp (by simp [v.2])⟩
      left_inv := fun u ↦ Subtype.ext (φ.nodeEquiv.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φ.nodeEquiv.apply_symm_apply v.1) }
  src_comm := by
    rintro (e | u)
    · change some (G.src (φ.channelEquiv e)) = some (φ.nodeEquiv (G.src e))
      rw [φ.src_comm]
    · rfl
  tgt_comm := by
    rintro (e | u)
    · change some (G.tgt (φ.channelEquiv e)) = some (φ.nodeEquiv (G.tgt e))
      rw [φ.tgt_comm]
    · rfl

/-- `G₂` is obtained from `G₁` by a single deterministic internal growth step if it is isomorphic
to an `Aut(G₁)`-invariant one-node future extension of `G₁`. -/
def IsDetInternalGrowthStep (G₁ G₂ : AcyclicMultigraph.{u}) : Prop :=
  ∃ P : Set G₁.Node, G₁.IsAutInvariantSubset P ∧
    Nonempty (DirectedMultigraph.Iso G₂.toDirectedMultigraph (G₁.futureExtendGraph P))

/-- A graph is non-rigid (possesses a non-trivial internal symmetry) if some automorphism moves at
least one node. -/
def HasNonTrivialAut (G : AcyclicMultigraph.{u}) : Prop :=
  ∃ (φ : Iso G G) (u : G.Node), φ.nodeEquiv u ≠ u

/-- Non-rigidity is strictly preserved under a deterministic internal growth step. -/
theorem hasNonTrivialAut_of_isDetInternalGrowthStep {G₁ G₂ : AcyclicMultigraph.{u}}
    (hstep : IsDetInternalGrowthStep G₁ G₂) (hsym : HasNonTrivialAut G₁) :
    HasNonTrivialAut G₂ := by
  rcases hstep with ⟨P, hP, ⟨ψ⟩⟩
  rcases hsym with ⟨φ, u, hmove⟩
  let φ' : DirectedMultigraph.Iso (G₁.futureExtendGraph P) (G₁.futureExtendGraph P) :=
    φ.extendFuture hP
  let x : (G₁.futureExtendGraph P).Node := some u
  refine ⟨ψ.trans (φ'.trans ψ.symm), ψ.symm.nodeEquiv x, ?_⟩
  intro heq
  have h1 : ψ.nodeEquiv ((ψ.trans (φ'.trans ψ.symm)).nodeEquiv (ψ.symm.nodeEquiv x)) =
      ψ.nodeEquiv (ψ.symm.nodeEquiv x) := congrArg ψ.nodeEquiv heq
  simp only [DirectedMultigraph.Iso.trans, DirectedMultigraph.Iso.symm, Equiv.trans_apply,
    Equiv.apply_symm_apply] at h1
  exact hmove (Option.some.inj h1)

/-- No finite sequence of deterministic internal (`Aut`-invariant) growth steps starting from a
symmetric bounded system `G₀` can ever reach a rigid/asymmetric system. -/
theorem no_deterministic_symmetry_breaking {G₀ G₁ : AcyclicMultigraph.{u}}
    (hchain : Relation.ReflTransGen IsDetInternalGrowthStep G₀ G₁)
    (hsym : HasNonTrivialAut G₀) :
    HasNonTrivialAut G₁ := by
  induction hchain with
  | refl => exact hsym
  | tail _ hstep ih => exact hasNonTrivialAut_of_isDetInternalGrowthStep hstep ih

/-- Transporting a one-node future extension along any multigraph isomorphism `φ : G₁ ≅ G₂`
yields an isomorphism `G₁.futureExtendGraph P ≅ G₂.futureExtendGraph (φ.nodeEquiv '' P)`. -/
def Iso.futureExtendImage {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂) (P : Set G₁.Node) :
    DirectedMultigraph.Iso (G₁.futureExtendGraph P)
      (G₂.futureExtendGraph (φ.nodeEquiv '' P)) where
  nodeEquiv := Equiv.optionCongr φ.nodeEquiv
  channelEquiv := Equiv.sumCongr φ.channelEquiv
    { toFun := fun u ↦ ⟨φ.nodeEquiv u.1, ⟨u.1, u.2, rfl⟩⟩
      invFun := fun v ↦ ⟨φ.nodeEquiv.symm v.1, by
        rcases v.2 with ⟨u, hu, heq⟩
        have h : φ.nodeEquiv.symm v.1 = u := by
          rw [← heq, Equiv.symm_apply_apply]
        exact h ▸ hu⟩
      left_inv := fun u ↦ Subtype.ext (φ.nodeEquiv.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φ.nodeEquiv.apply_symm_apply v.1) }
  src_comm := by
    rintro (e | u)
    · change some (G₂.src (φ.channelEquiv e)) = some (φ.nodeEquiv (G₁.src e))
      rw [φ.src_comm]
    · rfl
  tgt_comm := by
    rintro (e | u)
    · change some (G₂.tgt (φ.channelEquiv e)) = some (φ.nodeEquiv (G₁.tgt e))
      rw [φ.tgt_comm]
    · rfl

/-- Attaching a fresh future node to `{u}` vs. `{φ u}` produces isomorphic directed multigraphs
for any automorphism `φ : Iso G G`. -/
def futureExtend_singleton_iso_of_aut (φ : Iso G G) (u : G.Node) :
    DirectedMultigraph.Iso (G.futureExtendGraph {u})
      (G.futureExtendGraph {φ.nodeEquiv u}) := by
  have himg : φ.nodeEquiv '' ({u} : Set G.Node) = {φ.nodeEquiv u} := Set.image_singleton
  exact himg ▸ φ.futureExtendImage {u}

instance instNonemptyFutureExtendNode (P : Set G.Node)
    (horb : (G.futureExtendGraph P).orbitQuotient.IsAcyclic) :
    Nonempty (G.futureExtend P horb).Node :=
  ⟨none⟩

/-- In the `BoundedSystem` quotient, single-parent future extensions depend only on the
`Aut(G)`-orbit of the parent node. -/
theorem ofGraph_futureExtend_singleton_eq_of_aut (φ : Iso G G) (u : G.Node)
    (horb : (G.futureExtendGraph {u}).orbitQuotient.IsAcyclic) :
    BoundedSystem.ofGraph (G.futureExtend {u} horb) =
      BoundedSystem.ofGraph (G.futureExtend {φ.nodeEquiv u}
        ((DirectedMultigraph.isAcyclic_orbitQuotient_iff_of_iso
          (G.futureExtend_singleton_iso_of_aut φ u)).mp horb)) :=
  (BoundedSystem.ofGraph_eq_ofGraph_iff _ _).mpr
    ⟨Sum.inl (G.futureExtend_singleton_iso_of_aut φ u)⟩

end GrowthDeterminismNoGo

end AcyclicMultigraph
