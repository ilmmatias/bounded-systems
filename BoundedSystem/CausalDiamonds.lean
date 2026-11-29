module

public import BoundedSystem.Subsystems

/-!
This module develops reversal-invariant (`S_n × ℤ₂`) causal geometry, causal completion, and
Haag-duality obstructions for any arbitrary non-finite bounded system:

* Global edge reversal `G ↦ G.op` exchanges causal future and past (`causalFuture_op`,
  `causalPast_op`), swaps causal-diamond endpoints (`causalDiamond_op`), and strictly preserves
  spacelike separation, spacelike slices, and every local operator algebra (`regionAlgebra_op`,
  `regionCStar_op`).
* The spacelike causal complement `R' = causalComplement G R` and double causal complement
  `R'' = causalCompletion G R` form a reversal-invariant, isomorphism-covariant closure operator
  (`R ⊆ R''`, `R''' = R'`, `R'''' = R''`, `R''` is order-convex and contains every causal diamond
  between its points).
* Einstein locality holds in causal-complement form: every operator in `𝒜(R)`, and even in
  `𝒜(R'')`, lies in the algebraic commutant `Set.centralizer (𝒜(R') : Set _)`.
* Exact boundary-channel obstruction to Haag duality: every boundary channel `e` crossing between
  `R` and `Rᶜ` yields a non-zero operator `T_e` lying strictly inside `𝒜(R')' \ 𝒜(R)`, so Haag
  duality `𝒜(R) = 𝒜(R')'` fails for every non-closed region (`¬ IsClosedSubsystem G R`).
-/

@[expose] public section

universe u

namespace DirectedMultigraph

section ReversalLocalNet

variable (G : DirectedMultigraph.{u})

/-- Reversing all channels replaces each channel operator `T_e = |src e⟩⟨tgt e|` by its adjoint
`T_e† = |tgt e⟩⟨src e|`. -/
@[simp]
theorem channelOp_op (e : G.Channel) : G.op.channelOp e = star (G.channelOp e) := by
  change G.nodeMatrixUnit (G.tgt e) (G.src e) = star (G.nodeMatrixUnit (G.src e) (G.tgt e))
  exact (G.star_nodeMatrixUnit (G.src e) (G.tgt e)).symm

private theorem regionAlgebra_op_le (R : Set G.Node) :
    G.op.regionAlgebra R ≤ G.regionAlgebra R := by
  refine StarAlgebra.adjoin_le fun T hT ↦ ?_
  rcases hT with ⟨u, hu, rfl⟩ | ⟨e, hsrc, htgt, rfl⟩
  · exact G.nodeProj_mem_regionAlgebra hu
  · rw [G.channelOp_op e]
    exact star_mem (G.channelOp_mem_regionAlgebra htgt hsrc)

/-- The local `⋆`-subalgebra `𝒜_alg(R)` is strictly invariant under global reversal `G ↦ G.op`. -/
theorem regionAlgebra_op (R : Set G.Node) :
    G.op.regionAlgebra R = G.regionAlgebra R :=
  le_antisymm (G.regionAlgebra_op_le R) (G.op.regionAlgebra_op_le R)

/-- The Haag–Kastler local C⋆-subalgebra `𝒜(R)` is strictly invariant under global reversal
`G ↦ G.op`. -/
theorem regionCStar_op (R : Set G.Node) :
    G.op.regionCStar R = G.regionCStar R := by
  simp only [regionCStar, regionAlgebra_op]

end ReversalLocalNet

end DirectedMultigraph

namespace AcyclicMultigraph

section ReversalCausalGeometry

variable (G : AcyclicMultigraph.{u})

/-- Global reversal `G ↦ G.op` reverses the causal partial order (`u ≤_{op} v ↔ v ≤ u`). -/
theorem causal_le_op_iff (u v : G.Node) :
    G.op.toCausalNode u ≤ G.op.toCausalNode v ↔ G.toCausalNode v ≤ G.toCausalNode u :=
  ⟨fun ⟨p⟩ ↦ ⟨p.reverse⟩, fun ⟨p⟩ ↦ ⟨p.reverse⟩⟩

/-- Global reversal `G ↦ G.op` exchanges causal future `J⁺(u)` with causal past `J⁻(u)`. -/
theorem causalFuture_op (u : G.Node) : G.op.causalFuture u = G.causalPast u := by
  ext v
  exact G.causal_le_op_iff u v

/-- Global reversal `G ↦ G.op` exchanges causal past `J⁻(u)` with causal future `J⁺(u)`. -/
theorem causalPast_op (u : G.Node) : G.op.causalPast u = G.causalFuture u := by
  ext v
  exact G.causal_le_op_iff v u

/-- Global reversal `G ↦ G.op` swaps the endpoints of every causal diamond
`D_{op}(u, v) = D(v, u)`. -/
theorem causalDiamond_op (u v : G.Node) :
    G.op.causalDiamond u v = G.causalDiamond v u := by
  ext w
  simp only [mem_causalDiamond, G.causal_le_op_iff, and_comm]

/-- Spacelike incomparability is strictly invariant under global reversal `G ↦ G.op`. -/
theorem causallyIncomparable_op_iff (u v : G.Node) :
    G.op.CausallyIncomparable u v ↔ G.CausallyIncomparable u v := by
  simp only [CausallyIncomparable, G.causal_le_op_iff, and_comm]

/-- Spacelike separation of regions is strictly invariant under global reversal `G ↦ G.op`. -/
theorem spacelikeSeparated_op_iff (R₁ R₂ : Set G.Node) :
    G.op.SpacelikeSeparated R₁ R₂ ↔ G.SpacelikeSeparated R₁ R₂ := by
  simp only [SpacelikeSeparated, G.causallyIncomparable_op_iff]

/-- Being a spacelike slice is strictly invariant under global reversal `G ↦ G.op`. -/
theorem isSpacelikeSlice_op_iff (S : Set G.Node) :
    G.op.IsSpacelikeSlice S ↔ G.IsSpacelikeSlice S := by
  simp only [IsSpacelikeSlice, Set.Pairwise, G.causallyIncomparable_op_iff]

end ReversalCausalGeometry

section CausalCompletion

variable (G : AcyclicMultigraph.{u})

/-- The spacelike causal complement `R'` consisting of all nodes causally incomparable with every
node in `R`. -/
def causalComplement (R : Set G.Node) : Set G.Node :=
  { x : G.Node | ∀ y ∈ R, G.CausallyIncomparable x y }

/-- The causal completion (double causal complement) `R'' = (R')'` of a region `R`. -/
def causalCompletion (R : Set G.Node) : Set G.Node :=
  G.causalComplement (G.causalComplement R)

/-- A region `R` is causally complete if it equals its double causal complement (`R'' = R`). -/
def IsCausallyComplete (R : Set G.Node) : Prop :=
  G.causalCompletion R = R

@[simp]
theorem mem_causalComplement {R : Set G.Node} {x : G.Node} :
    x ∈ G.causalComplement R ↔ ∀ y ∈ R, G.CausallyIncomparable x y :=
  Iff.rfl

@[simp]
theorem mem_causalCompletion {R : Set G.Node} {x : G.Node} :
    x ∈ G.causalCompletion R ↔ ∀ z ∈ G.causalComplement R, G.CausallyIncomparable x z :=
  Iff.rfl

/-- `R'` is strictly invariant under global reversal `G ↦ G.op`. -/
theorem causalComplement_op (R : Set G.Node) :
    G.op.causalComplement R = G.causalComplement R := by
  ext x
  simp only [mem_causalComplement, G.causallyIncomparable_op_iff]

/-- `R''` is strictly invariant under global reversal `G ↦ G.op`. -/
theorem causalCompletion_op (R : Set G.Node) :
    G.op.causalCompletion R = G.causalCompletion R := by
  simp only [causalCompletion, G.causalComplement_op]

/-- `R₁ ⊆ R₂'` holds if and only if `R₁` and `R₂` are spacelike separated. -/
theorem subset_causalComplement_iff {R₁ R₂ : Set G.Node} :
    R₁ ⊆ G.causalComplement R₂ ↔ G.SpacelikeSeparated R₁ R₂ :=
  Iff.rfl

/-- Every region `R` is spacelike separated from its causal complement `R'`. -/
theorem spacelikeSeparated_causalComplement (R : Set G.Node) :
    G.SpacelikeSeparated R (G.causalComplement R) :=
  fun _ hx _ hy ↦ (hy _ hx).symm

/-- Every region `R` is disjoint from its causal complement `R'`. -/
theorem disjoint_causalComplement (R : Set G.Node) :
    Disjoint R (G.causalComplement R) :=
  G.disjoint_of_spacelikeSeparated (G.spacelikeSeparated_causalComplement R)

/-- Taking causal complements reverses inclusion (`R₁ ⊆ R₂ → R₂' ⊆ R₁'`). -/
theorem causalComplement_antitone {R₁ R₂ : Set G.Node} (h : R₁ ⊆ R₂) :
    G.causalComplement R₂ ⊆ G.causalComplement R₁ :=
  fun _ hx y hy ↦ hx y (h hy)

/-- Causal completion is extensive (`R ⊆ R''`). -/
theorem subset_causalCompletion (R : Set G.Node) : R ⊆ G.causalCompletion R :=
  fun _ hx _ hz ↦ (hz _ hx).symm

/-- Causal completion is monotone (`R₁ ⊆ R₂ → R₁'' ⊆ R₂''`). -/
theorem causalCompletion_mono {R₁ R₂ : Set G.Node} (h : R₁ ⊆ R₂) :
    G.causalCompletion R₁ ⊆ G.causalCompletion R₂ :=
  G.causalComplement_antitone (G.causalComplement_antitone h)

/-- The triple causal complement collapses to the single causal complement (`R''' = R'`). -/
@[simp]
theorem causalComplement_causalCompletion (R : Set G.Node) :
    G.causalComplement (G.causalCompletion R) = G.causalComplement R :=
  Set.Subset.antisymm
    (G.causalComplement_antitone (G.subset_causalCompletion R))
    (G.subset_causalCompletion (G.causalComplement R))

/-- Causal completion is idempotent (`R'''' = R''`). -/
@[simp]
theorem causalCompletion_idem (R : Set G.Node) :
    G.causalCompletion (G.causalCompletion R) = G.causalCompletion R := by
  change G.causalComplement (G.causalComplement (G.causalCompletion R)) = _
  rw [G.causalComplement_causalCompletion]
  rfl

/-- Every causal complement `R'` is automatically causally complete. -/
theorem isCausallyComplete_causalComplement (R : Set G.Node) :
    G.IsCausallyComplete (G.causalComplement R) :=
  G.causalComplement_causalCompletion R

/-- Every causal completion `R''` is causally complete. -/
theorem isCausallyComplete_causalCompletion (R : Set G.Node) :
    G.IsCausallyComplete (G.causalCompletion R) :=
  G.causalCompletion_idem R

@[simp]
theorem causalComplement_empty : G.causalComplement ∅ = Set.univ := by
  ext x
  simp

@[simp]
theorem causalComplement_univ : G.causalComplement Set.univ = ∅ := by
  ext x
  simp only [mem_causalComplement, Set.mem_univ, forall_true_left, Set.mem_empty_iff_false,
    iff_false, not_forall]
  exact ⟨x, fun h ↦ h.1 le_rfl⟩

@[simp]
theorem causalCompletion_empty : G.causalCompletion ∅ = ∅ := by
  simp [causalCompletion]

@[simp]
theorem causalCompletion_univ : G.causalCompletion Set.univ = Set.univ := by
  simp [causalCompletion]

/-- Any node lying causally between two nodes of `R''` also lies in `R''`. -/
theorem causalCompletion_convex {R : Set G.Node} {x y z : G.Node}
    (hx : x ∈ G.causalCompletion R) (hz : z ∈ G.causalCompletion R)
    (hxy : G.toCausalNode x ≤ G.toCausalNode y) (hyz : G.toCausalNode y ≤ G.toCausalNode z) :
    y ∈ G.causalCompletion R := by
  intro w hw
  have hxw := hx w hw
  have hzw := hz w hw
  exact ⟨fun hyw ↦ hxw.1 (hxy.trans hyw), fun hwy ↦ hzw.2 (hwy.trans hyz)⟩

/-- Every causal completion `R''` contains the full causal diamond `D(u, v)` between any two of
its nodes. -/
theorem causalDiamond_subset_causalCompletion {R : Set G.Node} {u v : G.Node}
    (hu : u ∈ G.causalCompletion R) (hv : v ∈ G.causalCompletion R) :
    G.causalDiamond u v ⊆ G.causalCompletion R :=
  fun _ ⟨huw, hwv⟩ ↦ G.causalCompletion_convex hu hv huw hwv

/-- Multigraph isomorphisms intertwine causal complements (`(φ '' R)' = φ '' R'`). -/
theorem Iso.causalComplement_image {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂)
    (R : Set G₁.Node) :
    G₂.causalComplement (φ.nodeEquiv '' R) = φ.nodeEquiv '' G₁.causalComplement R := by
  ext y
  constructor
  · intro hy
    refine ⟨φ.symm.nodeEquiv y, fun x hx ↦ ?_, φ.nodeEquiv.apply_symm_apply y⟩
    have h := hy (φ.nodeEquiv x) ⟨x, hx, rfl⟩
    rw [causallyIncomparable_iff_of_iso φ]
    simpa [DirectedMultigraph.Iso.symm, φ.nodeEquiv.apply_symm_apply] using h
  · rintro ⟨x, hx, rfl⟩ z ⟨w, hw, rfl⟩
    exact (causallyIncomparable_iff_of_iso φ x w).mp (hx w hw)

/-- Multigraph isomorphisms intertwine causal completions (`(φ '' R)'' = φ '' R''`). -/
theorem Iso.causalCompletion_image {G₁ G₂ : AcyclicMultigraph.{u}} (φ : Iso G₁ G₂)
    (R : Set G₁.Node) :
    G₂.causalCompletion (φ.nodeEquiv '' R) = φ.nodeEquiv '' G₁.causalCompletion R := by
  simp only [causalCompletion, Iso.causalComplement_image]

end CausalCompletion

section HaagDualityObstruction

variable (G : AcyclicMultigraph.{u})

/-- Every operator in `𝒜(R)` commutes with every operator in `𝒜(R')`, hence lies in the commutant
`Set.centralizer (𝒜(R') : Set _)`. -/
theorem regionCStar_subset_centralizer_causalComplement (R : Set G.Node) :
    (G.regionCStar R : Set (G.NodeHilbert →L[ℂ] G.NodeHilbert)) ⊆
      Set.centralizer (G.regionCStar (G.causalComplement R) : Set _) := by
  intro T hT A hA
  exact (G.regionCStar_commute_of_spacelikeSeparated
    (G.spacelikeSeparated_causalComplement R) hT hA).symm.eq

/-- Even the enlarged algebra `𝒜(R'')` of the causal completion commutes with `𝒜(R')`. -/
theorem regionCStar_causalCompletion_subset_centralizer_causalComplement (R : Set G.Node) :
    (G.regionCStar (G.causalCompletion R) : Set (G.NodeHilbert →L[ℂ] G.NodeHilbert)) ⊆
      Set.centralizer (G.regionCStar (G.causalComplement R) : Set _) := by
  have h := G.regionCStar_subset_centralizer_causalComplement (G.causalCompletion R)
  rwa [G.causalComplement_causalCompletion] at h

/-- Any channel crossing the boundary of `R` (in either direction) has neither endpoint in `R'`, so
its channel operator `T_e` commutes with every operator in `𝒜(R')`. -/
theorem channelOp_mem_centralizer_causalComplement_of_boundary {R : Set G.Node} {e : G.Channel}
    (hb : (G.src e ∈ R ∧ G.tgt e ∉ R) ∨ (G.src e ∉ R ∧ G.tgt e ∈ R)) :
    G.channelOp e ∈ Set.centralizer (G.regionCStar (G.causalComplement R) : Set _) := by
  have hle : G.toCausalNode (G.src e) ≤ G.toCausalNode (G.tgt e) :=
    (G.causal_lt_of_channelBetween ⟨e, rfl, rfl⟩).le
  have hsrc_not : G.src e ∉ G.causalComplement R := by
    intro hmem
    rcases hb with ⟨hs, _⟩ | ⟨_, ht⟩
    · exact (hmem (G.src e) hs).1 le_rfl
    · exact (hmem (G.tgt e) ht).1 hle
  have htgt_not : G.tgt e ∉ G.causalComplement R := by
    intro hmem
    rcases hb with ⟨hs, _⟩ | ⟨_, ht⟩
    · exact (hmem (G.src e) hs).2 hle
    · exact (hmem (G.tgt e) ht).1 le_rfl
  let S : Set G.Node := {G.src e, G.tgt e}
  have hdisj : Disjoint S (G.causalComplement R) := by
    refine Set.disjoint_left.mpr fun u hu hcomp ↦ ?_
    rcases hu with rfl | rfl
    · exact hsrc_not hcomp
    · exact htgt_not hcomp
  have hTe : G.channelOp e ∈ G.regionCStar S :=
    G.channelOp_mem_regionCStar (by simp [S]) (by simp [S])
  intro A hA
  exact (G.toDirectedMultigraph.regionCStar_commute_of_disjoint hdisj hTe hA).symm.eq

/-- No boundary channel operator `T_e` crossing between `R` and `Rᶜ` belongs to `𝒜(R)`. -/
theorem channelOp_notMem_regionCStar_of_boundary {R : Set G.Node} {e : G.Channel}
    (hb : (G.src e ∈ R ∧ G.tgt e ∉ R) ∨ (G.src e ∉ R ∧ G.tgt e ∈ R)) :
    G.channelOp e ∉ G.regionCStar R := by
  intro hmem
  have hcomm := G.toDirectedMultigraph.commute_regionProj_of_mem_regionCStar R hmem
  have hiff := (G.toDirectedMultigraph.commute_regionProj_channelOp_iff R e).mp hcomm
  rcases hb with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact ht (hiff.mp hs)
  · exact hs (hiff.mpr ht)

/-- Whenever `R` is not a closed subsystem (`¬ IsClosedSubsystem G R`), there exists a channel
operator `T_e` in `𝒜(R')' \ 𝒜(R)`, so Haag duality `𝒜(R) = 𝒜(R')'` fails strictly. -/
theorem not_haagDuality_of_not_isClosedSubsystem {R : Set G.Node}
    (hopen : ¬ G.IsClosedSubsystem R) :
    (G.regionCStar R : Set (G.NodeHilbert →L[ℂ] G.NodeHilbert)) ≠
      Set.centralizer (G.regionCStar (G.causalComplement R) : Set _) := by
  have hbd : G.HasBoundaryChannel R := by
    rwa [G.isClosedSubsystem_iff_not_hasBoundaryChannel, not_not] at hopen
  obtain ⟨e, hb⟩ := hbd
  intro heq
  have hmem_cent := G.channelOp_mem_centralizer_causalComplement_of_boundary hb
  rw [← heq] at hmem_cent
  exact G.channelOp_notMem_regionCStar_of_boundary hb hmem_cent

end HaagDualityObstruction

end AcyclicMultigraph
