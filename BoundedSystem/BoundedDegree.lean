module

public import BoundedSystem.HilbertRep
public import Mathlib.Algebra.Order.Chebyshev

/-!
This module proves the bounded-degree Schur-test counterpart to
`infiniteStarGraph_partial_sum_norm_ge_sqrt` and bridges finite internal dynamics to infinite
bounded-degree systems:

* `BoundedDegree G dOut dIn`: finite outgoing and incoming channel fibers of cardinality `≤ dOut`
  and `≤ dIn` at every node `u : G.Node` (with `BoundedDegree.ofFinite`, `BoundedDegree.mapIso`,
  and the bi-infinite chain example `intChainBoundedDegree : intChainGraph.BoundedDegree 1 1`).
* `globalAdj G h : G.NodeHilbert →L[ℂ] G.NodeHilbert`: the canonical global bounded adjacency
  operator `(A ψ) u = ∑_{src e = u} ψ (tgt e)` constructed via the exact Schur-test bound
  `‖A‖ ≤ √(dOut * dIn)` (`norm_globalAdj_le`), independent of the `BoundedDegree` witness
  (`globalAdj_eq_of_boundedDegree`) and unitarily covariant under multigraph isomorphisms
  (`Iso.conjOpEquiv_globalAdj`).
* On any channel-finite graph, `globalAdj G h = ∑ e, channelOp G e`, landing in
  `LocalChannelAlgebra G` and `LocalChannelCStar G` and fixed by every graph automorphism
  `φ : Iso G G`.
* Whenever `G` admits no directed walk of length `k`, `(globalAdj G h) ^ k = 0` and
  `1 - z • globalAdj G h` is unconditionally invertible in `B(ℓ²(G.Node))` for every `z : ℂ` with
  exact finite Neumann-series inverse `∑_{m < k} z^m • (globalAdj G h)^m`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Finset

universe u

namespace DirectedMultigraph

section BoundedDegreeConstruction

variable (G : DirectedMultigraph.{u})

/-- Bounded out-degree (`≤ dOut`) and in-degree (`≤ dIn`) witness on a directed multigraph `G`,
providing finite outgoing and incoming channel fibers at every node. -/
structure BoundedDegree (dOut dIn : ℕ) where
  /-- Finite set of channels leaving node `u`. -/
  outEdges : G.Node → Finset G.Channel
  /-- Finite set of channels entering node `v`. -/
  inEdges : G.Node → Finset G.Channel
  /-- `outEdges u` consists of exactly the channels with source `u`. -/
  mem_outEdges : ∀ u e, e ∈ outEdges u ↔ G.src e = u
  /-- `inEdges v` consists of exactly the channels with target `v`. -/
  mem_inEdges : ∀ v e, e ∈ inEdges v ↔ G.tgt e = v
  /-- Uniform upper bound on out-degree. -/
  card_outEdges_le : ∀ u, (outEdges u).card ≤ dOut
  /-- Uniform upper bound on in-degree. -/
  card_inEdges_le : ∀ v, (inEdges v).card ≤ dIn

/-- Every channel-finite multigraph has bounded degree `(card Channel, card Channel)`. -/
noncomputable def BoundedDegree.ofFinite [Fintype G.Channel] :
    G.BoundedDegree (Fintype.card G.Channel) (Fintype.card G.Channel) :=
  letI := Classical.decEq G.Node
  { outEdges := fun u ↦ Finset.univ.filter (fun e ↦ G.src e = u)
    inEdges := fun v ↦ Finset.univ.filter (fun e ↦ G.tgt e = v)
    mem_outEdges := fun u e ↦ by simp
    mem_inEdges := fun v e ↦ by simp
    card_outEdges_le := fun u ↦ Finset.card_le_univ _
    card_inEdges_le := fun v ↦ Finset.card_le_univ _ }

/-- Transport a `BoundedDegree` witness along any multigraph isomorphism `φ : G₁ ≅ G₂`. -/
noncomputable def BoundedDegree.mapIso {G₁ G₂ : DirectedMultigraph.{u}} {dOut dIn : ℕ}
    (φ : Iso G₁ G₂) (h : G₁.BoundedDegree dOut dIn) : G₂.BoundedDegree dOut dIn where
  outEdges v := (h.outEdges (φ.nodeEquiv.symm v)).map φ.channelEquiv.toEmbedding
  inEdges v := (h.inEdges (φ.nodeEquiv.symm v)).map φ.channelEquiv.toEmbedding
  mem_outEdges v e := by
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, h.mem_outEdges]
    constructor
    · rintro ⟨e₁, hsrc, rfl⟩
      rw [φ.src_comm, hsrc, Equiv.apply_symm_apply]
    · intro hsrc
      refine ⟨φ.channelEquiv.symm e, ?_, Equiv.apply_symm_apply _ _⟩
      apply φ.nodeEquiv.injective
      rw [← φ.src_comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hsrc]
  mem_inEdges v e := by
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, h.mem_inEdges]
    constructor
    · rintro ⟨e₁, htgt, rfl⟩
      rw [φ.tgt_comm, htgt, Equiv.apply_symm_apply]
    · intro htgt
      refine ⟨φ.channelEquiv.symm e, ?_, Equiv.apply_symm_apply _ _⟩
      apply φ.nodeEquiv.injective
      rw [← φ.tgt_comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply, htgt]
  card_outEdges_le v := by
    rw [Finset.card_map]
    exact h.card_outEdges_le _
  card_inEdges_le v := by
    rw [Finset.card_map]
    exact h.card_inEdges_le _

/-- Pointwise coordinate formula for the global adjacency operator:
`(A ψ) u = ∑_{src e = u} ψ(tgt e)`.
-/
def globalAdjCoord {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (ψ : G.NodeHilbert) (u : G.Node) : ℂ :=
  ∑ e ∈ h.outEdges u, ψ (G.tgt e)

/-- Finite-sum Schur-test bound: for every finite node set `F`,
`∑_{u ∈ F} ‖(A ψ) u‖^2 ≤ dOut * dIn * ∑'_v ‖ψ v‖^2`. -/
theorem sum_norm_globalAdjCoord_sq_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (ψ : G.NodeHilbert) (F : Finset G.Node) :
    ∑ u ∈ F, ‖G.globalAdjCoord h ψ u‖ ^ 2 ≤
      ((dOut : ℝ) * (dIn : ℝ)) * ∑' v : G.Node, ‖ψ v‖ ^ 2 := by
  classical
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hψ_summ : Summable (fun v : G.Node ↦ ‖ψ v‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (memℓp_gen_iff hp).mp (lp.memℓp ψ)
  have hcoord : ∀ u : G.Node,
      ‖G.globalAdjCoord h ψ u‖ ^ 2 ≤
        (dOut : ℝ) * ∑ e ∈ h.outEdges u, ‖ψ (G.tgt e)‖ ^ 2 := by
    intro u
    have htri : ‖G.globalAdjCoord h ψ u‖ ≤ ∑ e ∈ h.outEdges u, ‖ψ (G.tgt e)‖ :=
      norm_sum_le (h.outEdges u) (fun e ↦ ψ (G.tgt e))
    have hsq1 : ‖G.globalAdjCoord h ψ u‖ ^ 2 ≤ (∑ e ∈ h.outEdges u, ‖ψ (G.tgt e)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ e ∈ h.outEdges u, ‖ψ (G.tgt e)‖) ^ 2 ≤
        ((h.outEdges u).card : ℝ) * ∑ e ∈ h.outEdges u, ‖ψ (G.tgt e)‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard : ((h.outEdges u).card : ℝ) ≤ (dOut : ℝ) :=
      Nat.cast_le.mpr (h.card_outEdges_le u)
    have hsum_nn : 0 ≤ ∑ e ∈ h.outEdges u, ‖ψ (G.tgt e)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right hcard hsum_nn))
  have hstep1 :
      ∑ u ∈ F, ‖G.globalAdjCoord h ψ u‖ ^ 2 ≤
        (dOut : ℝ) * ∑ u ∈ F, ∑ e ∈ h.outEdges u, ‖ψ (G.tgt e)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦ hcoord u
  let E_F : Finset G.Channel := F.biUnion h.outEdges
  have hdisj : Set.PairwiseDisjoint (F : Set G.Node) h.outEdges := by
    intro u₁ _ u₂ _ hne
    change Disjoint (h.outEdges u₁) (h.outEdges u₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact hne (((h.mem_outEdges u₁ e).mp he₁).symm.trans ((h.mem_outEdges u₂ e).mp he₂))
  have hbi : ∑ u ∈ F, ∑ e ∈ h.outEdges u, ‖ψ (G.tgt e)‖ ^ 2 =
      ∑ e ∈ E_F, ‖ψ (G.tgt e)‖ ^ 2 :=
    (Finset.sum_biUnion hdisj).symm
  let V_F : Finset G.Node := E_F.image G.tgt
  have hfib : ∑ e ∈ E_F, ‖ψ (G.tgt e)‖ ^ 2 =
      ∑ v ∈ V_F, ∑ e ∈ E_F.filter (fun e ↦ G.tgt e = v), ‖ψ (G.tgt e)‖ ^ 2 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun e he ↦ Finset.mem_image_of_mem G.tgt he) _
  have hstep2 : ∑ e ∈ E_F, ‖ψ (G.tgt e)‖ ^ 2 ≤
      (dIn : ℝ) * ∑ v ∈ V_F, ‖ψ v‖ ^ 2 := by
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hconst :
        ∑ e ∈ E_F.filter (fun e ↦ G.tgt e = v), ‖ψ (G.tgt e)‖ ^ 2 =
          ((E_F.filter (fun e ↦ G.tgt e = v)).card : ℝ) * ‖ψ v‖ ^ 2 := by
      have hcongr :
          ∑ e ∈ E_F.filter (fun e ↦ G.tgt e = v), ‖ψ (G.tgt e)‖ ^ 2 =
            ∑ _e ∈ E_F.filter (fun e ↦ G.tgt e = v), ‖ψ v‖ ^ 2 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [(Finset.mem_filter.mp he).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub : E_F.filter (fun e ↦ G.tgt e = v) ⊆ h.inEdges v := by
      intro e he
      exact (h.mem_inEdges v e).mpr (Finset.mem_filter.mp he).2
    have hcard : ((E_F.filter (fun e ↦ G.tgt e = v)).card : ℝ) ≤ (dIn : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (h.card_inEdges_le v))
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hstep3 : ∑ v ∈ V_F, ‖ψ v‖ ^ 2 ≤ ∑' v : G.Node, ‖ψ v‖ ^ 2 :=
    hψ_summ.sum_le_tsum V_F (fun _ _ ↦ sq_nonneg _)
  calc
    ∑ u ∈ F, ‖G.globalAdjCoord h ψ u‖ ^ 2
      ≤ (dOut : ℝ) * ∑ e ∈ E_F, ‖ψ (G.tgt e)‖ ^ 2 := by rwa [← hbi]
    _ ≤ (dOut : ℝ) * ((dIn : ℝ) * ∑ v ∈ V_F, ‖ψ v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg _)
    _ = ((dOut : ℝ) * (dIn : ℝ)) * ∑ v ∈ V_F, ‖ψ v‖ ^ 2 := by ring
    _ ≤ ((dOut : ℝ) * (dIn : ℝ)) * ∑' v : G.Node, ‖ψ v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)

/-- Underlying `NodeHilbert`-valued map for `globalAdj`. -/
noncomputable def globalAdjVec {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (ψ : G.NodeHilbert) : G.NodeHilbert :=
  ⟨G.globalAdjCoord h ψ, by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    have hsumm : Summable (fun u : G.Node ↦ ‖G.globalAdjCoord h ψ u‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) (G.sum_norm_globalAdjCoord_sq_le h ψ)
    exact memℓp_gen (by simpa [h2, Real.rpow_two] using hsumm)⟩

theorem norm_globalAdjVec_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (ψ : G.NodeHilbert) :
    ‖G.globalAdjVec h ψ‖ ≤ Real.sqrt ((dOut : ℝ) * (dIn : ℝ)) * ‖ψ‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hsq : ∀ x : G.NodeHilbert, ‖x‖ ^ 2 = ∑' u : G.Node, ‖x u‖ ^ 2 := by
    intro x
    rw [lp.norm_eq_tsum_rpow hp, h2]
    have hnn : 0 ≤ ∑' u : G.Node, ‖x u‖ ^ (2 : ℝ) := tsum_nonneg fun u ↦ by positivity
    have hpow : ((∑' u : G.Node, ‖x u‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) =
        ∑' u : G.Node, ‖x u‖ ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    simpa [Real.rpow_two] using hpow
  have htsum : ∑' u : G.Node, ‖G.globalAdjCoord h ψ u‖ ^ 2 ≤
      ((dOut : ℝ) * (dIn : ℝ)) * ∑' v : G.Node, ‖ψ v‖ ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (G.sum_norm_globalAdjCoord_sq_le h ψ)
  have hsq_le : ‖G.globalAdjVec h ψ‖ ^ 2 ≤
      (Real.sqrt ((dOut : ℝ) * (dIn : ℝ)) * ‖ψ‖) ^ 2 := by
    rw [hsq (G.globalAdjVec h ψ), mul_pow, Real.sq_sqrt (by positivity), hsq ψ]
    exact htsum
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- The canonical global bounded adjacency operator `A ∈ B(ℓ²(G.Node))` on any bounded-degree
directed multigraph `G`, acting by `(A ψ) u = ∑_{src e = u} ψ (tgt e)` with Schur-test bound
`‖A‖ ≤ √(dOut * dIn)`. -/
noncomputable def globalAdj {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    G.NodeHilbert →L[ℂ] G.NodeHilbert :=
  LinearMap.mkContinuous
    { toFun := G.globalAdjVec h
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext u
        change G.globalAdjCoord h (ψ₁ + ψ₂) u =
          G.globalAdjCoord h ψ₁ u + G.globalAdjCoord h ψ₂ u
        simp [globalAdjCoord, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by
        ext u
        change G.globalAdjCoord h (c • ψ) u = c * G.globalAdjCoord h ψ u
        simp [globalAdjCoord, Finset.mul_sum] }
    (Real.sqrt ((dOut : ℝ) * (dIn : ℝ)))
    (G.norm_globalAdjVec_le h)

theorem globalAdj_apply {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    (ψ : G.NodeHilbert) (u : G.Node) :
    G.globalAdj h ψ u = ∑ e ∈ h.outEdges u, ψ (G.tgt e) :=
  rfl

/-- Schur-test operator norm bound: `‖globalAdj G h‖ ≤ √(dOut * dIn)`. -/
theorem norm_globalAdj_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    ‖G.globalAdj h‖ ≤ Real.sqrt ((dOut : ℝ) * (dIn : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- `globalAdj` is independent of the chosen `BoundedDegree` witness. -/
theorem globalAdj_eq_of_boundedDegree {d₁ d₂ d₁' d₂' : ℕ}
    (h₁ : G.BoundedDegree d₁ d₂) (h₂ : G.BoundedDegree d₁' d₂') :
    G.globalAdj h₁ = G.globalAdj h₂ := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  ext u
  rw [globalAdj_apply, globalAdj_apply]
  have heq : h₁.outEdges u = h₂.outEdges u := by
    ext e
    rw [h₁.mem_outEdges, h₂.mem_outEdges]
  rw [heq]

/-- Action of `globalAdj` on orthonormal basis kets: `A |v⟩ = ∑_{tgt e = v} |src e⟩`. -/
theorem globalAdj_nodeKet {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) (v : G.Node) :
    G.globalAdj h (G.nodeKet v) = ∑ e ∈ h.inEdges v, G.nodeKet (G.src e) := by
  classical
  ext u
  rw [globalAdj_apply, lp.coeFn_sum, Finset.sum_apply]
  have hL : ∑ e ∈ h.outEdges u, G.nodeKet v (G.tgt e) =
      ((h.outEdges u).filter (fun e ↦ G.tgt e = v)).card := by
    have hcongr : ∑ e ∈ h.outEdges u, G.nodeKet v (G.tgt e) =
        ∑ e ∈ h.outEdges u, if G.tgt e = v then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [nodeKet_apply]
    rw [hcongr, Finset.sum_boole]
  have hR : ∑ e ∈ h.inEdges v, G.nodeKet (G.src e) u =
      ((h.inEdges v).filter (fun e ↦ G.src e = u)).card := by
    have hcongr : ∑ e ∈ h.inEdges v, G.nodeKet (G.src e) u =
        ∑ e ∈ h.inEdges v, if G.src e = u then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [nodeKet_apply]
      by_cases h' : u = G.src e <;> simp [h', eq_comm]
    rw [hcongr, Finset.sum_boole]
  rw [hL, hR]
  congr 1
  have hset : (h.outEdges u).filter (fun e ↦ G.tgt e = v) =
      (h.inEdges v).filter (fun e ↦ G.src e = u) := by
    ext e
    simp only [Finset.mem_filter, h.mem_outEdges, h.mem_inEdges, and_comm]
  rw [hset]

/-- Gauge covariance of `globalAdj` under any multigraph isomorphism `φ : G₁ ≅ G₂`. -/
theorem Iso.conjOpEquiv_globalAdj {G₁ G₂ : DirectedMultigraph.{u}} {dOut dIn : ℕ}
    (φ : Iso G₁ G₂) (h : G₁.BoundedDegree dOut dIn) :
    φ.conjOpEquiv (G₁.globalAdj h) = G₂.globalAdj (h.mapIso φ) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  ext v
  change φ.nodeUnitary (G₁.globalAdj h (φ.nodeUnitary.symm ψ)) v = G₂.globalAdj (h.mapIso φ) ψ v
  rw [Iso.nodeUnitary, lpTwoEquivUnitary_apply, globalAdj_apply, globalAdj_apply]
  change ∑ e ∈ h.outEdges (φ.nodeEquiv.symm v), ψ (φ.nodeEquiv (G₁.tgt e)) =
    ∑ e ∈ (h.outEdges (φ.nodeEquiv.symm v)).map φ.channelEquiv.toEmbedding, ψ (G₂.tgt e)
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [φ.tgt_comm]

/-- Automorphism invariance of `globalAdj`: every `φ : Iso G G` commutes with `globalAdj G h`. -/
theorem Iso.conjOpEquiv_globalAdj_self {dOut dIn : ℕ}
    (φ : Iso G G) (h : G.BoundedDegree dOut dIn) :
    φ.conjOpEquiv (G.globalAdj h) = G.globalAdj h := by
  rw [φ.conjOpEquiv_globalAdj h, G.globalAdj_eq_of_boundedDegree (h.mapIso φ) h]

end BoundedDegreeConstruction

section FiniteBridgeAndNilpotency

variable (G : DirectedMultigraph.{u})

/-- On any channel-finite multigraph, `globalAdj G h` equals the finite sum of rank-1 channel
partial isometries `∑ e, T_e`. -/
theorem globalAdj_eq_sum_channelOp [Fintype G.Channel] {dOut dIn : ℕ}
    (h : G.BoundedDegree dOut dIn) :
    G.globalAdj h = ∑ e : G.Channel, G.channelOp e := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  ext u
  rw [globalAdj_apply, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  have hR : ∑ e : G.Channel, G.channelOp e ψ u =
      ∑ e : G.Channel, if u = G.src e then ψ (G.tgt e) else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [channelOp, nodeMatrixUnit_apply, lp.coeFn_smul, Pi.smul_apply, nodeKet_apply]
    by_cases hu : u = G.src e <;> simp [hu]
  rw [hR, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [h.mem_outEdges, eq_comm]

theorem globalAdj_mem_localChannelAlgebra [Finite G.Channel] {dOut dIn : ℕ}
    (h : G.BoundedDegree dOut dIn) :
    G.globalAdj h ∈ G.LocalChannelAlgebra := by
  let _ := Fintype.ofFinite G.Channel
  rw [G.globalAdj_eq_sum_channelOp h]
  exact sum_mem fun e _ ↦ (G.channelElem e).2

theorem globalAdj_mem_localChannelCStar [Finite G.Channel] {dOut dIn : ℕ}
    (h : G.BoundedDegree dOut dIn) :
    G.globalAdj h ∈ G.LocalChannelCStar :=
  G.LocalChannelAlgebra.le_topologicalClosure (G.globalAdj_mem_localChannelAlgebra h)

/-- If `(A^k ψ) u ≠ 0`, then there is a directed walk of length `k` from `u` to some node `v` with
`ψ v ≠ 0`. -/
theorem exists_walk_of_globalAdj_pow_apply_ne_zero {dOut dIn : ℕ}
    (h : G.BoundedDegree dOut dIn) :
    ∀ (k : ℕ) (ψ : G.NodeHilbert) (u : G.Node),
      ((G.globalAdj h ^ k) ψ) u ≠ 0 →
        ∃ (v : G.Node) (p : G.Walk u v), p.length = k ∧ ψ v ≠ 0
  | 0, ψ, u, hne => ⟨u, .nil, rfl, by simpa using hne⟩
  | k + 1, ψ, u, hne => by
    have hpow : ((G.globalAdj h ^ (k + 1)) ψ) u =
        ((G.globalAdj h ^ k) (G.globalAdj h ψ)) u := by
      rw [pow_succ]
      rfl
    rw [hpow] at hne
    obtain ⟨v, p, hlen, hv⟩ :=
      exists_walk_of_globalAdj_pow_apply_ne_zero h k (G.globalAdj h ψ) u hne
    rw [globalAdj_apply] at hv
    obtain ⟨e, he, hψe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    have hsrc : G.src e = v := (h.mem_outEdges v e).mp he
    exact ⟨G.tgt e, p.cons ⟨e, hsrc, rfl⟩, by simp [Walk.length_cons, hlen], hψe⟩

/-- If `G` has no directed walk of length `k`, then `(globalAdj G h) ^ k = 0`. -/
theorem globalAdj_pow_eq_zero_of_no_walk {dOut dIn : ℕ}
    (h : G.BoundedDegree dOut dIn) {k : ℕ}
    (hdepth : ∀ (u v : G.Node) (p : G.Walk u v), p.length ≠ k) :
    G.globalAdj h ^ k = 0 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  ext u
  by_contra hne
  obtain ⟨v, p, hlen, _⟩ := G.exists_walk_of_globalAdj_pow_apply_ne_zero h k ψ u hne
  exact hdepth u v p hlen

/-- When `A^k = 0`, `∑_{m < k} z^m • A^m` is an exact two-sided inverse to
`1 - z • A` in `B(ℓ²(G.Node))` for every complex coupling `z : ℂ`. -/
theorem globalRetardedPropagator_mul_right {dOut dIn : ℕ}
    (h : G.BoundedDegree dOut dIn) {k : ℕ}
    (hnil : G.globalAdj h ^ k = 0) (z : ℂ) :
    (1 - z • G.globalAdj h) * (∑ m ∈ Finset.range k, z ^ m • G.globalAdj h ^ m) = 1 := by
  have hsum : (∑ m ∈ Finset.range k, (z • G.globalAdj h) ^ m) =
      ∑ m ∈ Finset.range k, z ^ m • G.globalAdj h ^ m := by
    refine Finset.sum_congr rfl fun m _ ↦ smul_pow z (G.globalAdj h) m
  rw [← hsum]
  have hgeom := mul_neg_geom_sum (z • G.globalAdj h) k
  have hpow : (z • G.globalAdj h) ^ k = 0 := by
    rw [smul_pow, hnil, smul_zero]
  rw [hpow, sub_zero] at hgeom
  exact hgeom

theorem globalRetardedPropagator_mul_left {dOut dIn : ℕ}
    (h : G.BoundedDegree dOut dIn) {k : ℕ}
    (hnil : G.globalAdj h ^ k = 0) (z : ℂ) :
    (∑ m ∈ Finset.range k, z ^ m • G.globalAdj h ^ m) * (1 - z • G.globalAdj h) = 1 := by
  have hsum : (∑ m ∈ Finset.range k, (z • G.globalAdj h) ^ m) =
      ∑ m ∈ Finset.range k, z ^ m • G.globalAdj h ^ m := by
    refine Finset.sum_congr rfl fun m _ ↦ smul_pow z (G.globalAdj h) m
  rw [← hsum]
  have hgeom := geom_sum_mul_neg (z • G.globalAdj h) k
  have hpow : (z • G.globalAdj h) ^ k = 0 := by
    rw [smul_pow, hnil, smul_zero]
  rw [hpow, sub_zero] at hgeom
  exact hgeom

end FiniteBridgeAndNilpotency

section IntChainExample

open AcyclicMultigraph

/-- The bi-infinite integer chain `intChainGraph` has uniform out-degree `1` and in-degree `1`,
contrasting with `infiniteStarGraph_partial_sum_norm_ge_sqrt`. -/
def intChainBoundedDegree : intChainGraph.BoundedDegree 1 1 where
  outEdges u := {u}
  inEdges v := {v - 1}
  mem_outEdges u e := by
    change e ∈ ({u} : Finset ℤ) ↔ e = u
    simp
  mem_inEdges v e := by
    change e ∈ ({v - 1} : Finset ℤ) ↔ e + 1 = v
    simp only [Finset.mem_singleton]
    omega
  card_outEdges_le _ := by simp
  card_inEdges_le _ := by simp

/-- On `intChainGraph`, the global adjacency operator is a bounded contraction (`‖A‖ ≤ 1`). -/
theorem norm_intChain_globalAdj_le_one :
    ‖intChainGraph.globalAdj intChainBoundedDegree‖ ≤ 1 := by
  simpa using intChainGraph.norm_globalAdj_le intChainBoundedDegree

end IntChainExample

end DirectedMultigraph
