module

public import BoundedSystem.Information

/-!
This module formalizes causal embeddings, inductive (`|N| → ∞`) limits of local operator algebras,
and quantitative tracial degeneration as finite connected regions grow without bound:

* `CausalEmbedding G₁ G₂` captures injective graph homomorphisms preserving sources and targets,
  including canonical one-node future-growth embeddings `G ↪ G.futureExtend P`.
* Every causal embedding `emb : CausalEmbedding G₁ G₂` induces a canonical Hilbert-space linear
  isometry `emb.nodeIsometry : G₁.NodeHilbert →ₗᵢ[ℂ] G₂.NodeHilbert` satisfying `V† V = 1` and
  `V V† = P_{range emb.nodeMap}`, together with an isometric non-unital `⋆`-algebra embedding
  `emb.pushOp : B(ℓ²(G₁.Node)) →⋆ₙₐ[ℂ] B(ℓ²(G₂.Node))` sending `E_{u,v} ↦ E_{emb u, emb v}` and
  `T_e ↦ T_{emb e}`.
* Along any exhausting ascending chain of regions `R_0 ⊆ R_1 ⊆ ⋯` covering `G.Node`, the directed
  supremum `⨆ k, G.regionAlgebra (R_k)` equals `G.regionAlgebra Set.univ`, containing
  `LocalChannelAlgebra G`, and the norm closure of `⨆ k, G.regionCStar (R_k)` equals
  `G.regionCStar Set.univ`.
* For any positive tracial functional `τ` on `LocalChannelAlgebra G` and any finite subset `S`
  inside a non-trivial weakly connected component of `u₀`, `(τ P_{u₀}).re ≤ (τ 1).re / |S|`,
  quantifying the `1 / |N|` degeneration of finite tracial weights in the `|N| → ∞` limit.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Finset

universe u

namespace DirectedMultigraph

section CausalEmbeddings

/-- An injective directed-multigraph homomorphism embedding `G₁` as a subnetwork of `G₂`. -/
structure CausalEmbedding (G₁ G₂ : DirectedMultigraph.{u}) where
  nodeMap : G₁.Node ↪ G₂.Node
  channelMap : G₁.Channel ↪ G₂.Channel
  src_comm : ∀ e : G₁.Channel, G₂.src (channelMap e) = nodeMap (G₁.src e)
  tgt_comm : ∀ e : G₁.Channel, G₂.tgt (channelMap e) = nodeMap (G₁.tgt e)

/-- Identity causal embedding of a directed multigraph into itself. -/
def CausalEmbedding.id (G : DirectedMultigraph.{u}) : CausalEmbedding G G where
  nodeMap := Function.Embedding.refl _
  channelMap := Function.Embedding.refl _
  src_comm _ := rfl
  tgt_comm _ := rfl

/-- Composition of causal embeddings. -/
def CausalEmbedding.comp {G₁ G₂ G₃ : DirectedMultigraph.{u}}
    (e₂ : CausalEmbedding G₂ G₃) (e₁ : CausalEmbedding G₁ G₂) : CausalEmbedding G₁ G₃ where
  nodeMap := e₁.nodeMap.trans e₂.nodeMap
  channelMap := e₁.channelMap.trans e₂.channelMap
  src_comm e := by
    change G₃.src (e₂.channelMap (e₁.channelMap e)) = e₂.nodeMap (e₁.nodeMap (G₁.src e))
    rw [e₂.src_comm, e₁.src_comm]
  tgt_comm e := by
    change G₃.tgt (e₂.channelMap (e₁.channelMap e)) = e₂.nodeMap (e₁.nodeMap (G₁.tgt e))
    rw [e₂.tgt_comm, e₁.tgt_comm]

/-- Every multigraph isomorphism defines a causal embedding. -/
def CausalEmbedding.ofIso {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) :
    CausalEmbedding G₁ G₂ where
  nodeMap := φ.nodeEquiv.toEmbedding
  channelMap := φ.channelEquiv.toEmbedding
  src_comm := φ.src_comm
  tgt_comm := φ.tgt_comm

/-- Canonical causal embedding of `G` into any one-node future extension `G.futureExtend P`. -/
def CausalEmbedding.ofFutureExtend (G : AcyclicMultigraph.{u}) (P : Set G.Node) :
    CausalEmbedding G.toDirectedMultigraph (G.futureExtend P).toDirectedMultigraph where
  nodeMap := ⟨some, Option.some_injective _⟩
  channelMap := ⟨Sum.inl, Sum.inl_injective⟩
  src_comm _ := rfl
  tgt_comm _ := rfl

section EmbeddingOperators

variable {G₁ G₂ : DirectedMultigraph.{u}} (emb : CausalEmbedding G₁ G₂)

/-- Zero-extended coordinate function pushing `ψ ∈ ℓ²(G₁.Node)` into `G₂.Node → ℂ`. -/
noncomputable def CausalEmbedding.pushCoord (ψ : G₁.NodeHilbert) (v : G₂.Node) : ℂ :=
  letI := Classical.dec (∃ u : G₁.Node, emb.nodeMap u = v)
  if h : ∃ u : G₁.Node, emb.nodeMap u = v then ψ h.choose else 0

theorem CausalEmbedding.pushCoord_apply_mem (ψ : G₁.NodeHilbert) (u : G₁.Node) :
    emb.pushCoord ψ (emb.nodeMap u) = ψ u := by
  classical
  unfold pushCoord
  have hex : ∃ a : G₁.Node, emb.nodeMap a = emb.nodeMap u := ⟨u, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg (fun a ↦ ψ a) (emb.nodeMap.injective hex.choose_spec)

theorem CausalEmbedding.pushCoord_apply_notMem (ψ : G₁.NodeHilbert) {v : G₂.Node}
    (hv : v ∉ Set.range emb.nodeMap) :
    emb.pushCoord ψ v = 0 := by
  classical
  unfold pushCoord
  have hnot : ¬ ∃ a : G₁.Node, emb.nodeMap a = v := hv
  simp only [hnot, ↓reduceDIte]

theorem CausalEmbedding.summable_pushCoord (ψ : G₁.NodeHilbert) :
    Summable (fun v : G₂.Node ↦ ‖emb.pushCoord ψ v‖ ^ (2 : ENNReal).toReal) := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hψ : Summable (fun u : G₁.Node ↦ ‖ψ u‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp).mp (lp.memℓp ψ)
  have hcomp : ((fun v : G₂.Node ↦ ‖emb.pushCoord ψ v‖ ^ (2 : ENNReal).toReal) ∘ emb.nodeMap) =
      (fun u : G₁.Node ↦ ‖ψ u‖ ^ (2 : ENNReal).toReal) := by
    funext u
    change ‖emb.pushCoord ψ (emb.nodeMap u)‖ ^ (2 : ENNReal).toReal = _
    rw [emb.pushCoord_apply_mem]
  rw [← Function.Injective.summable_iff emb.nodeMap.injective
    (fun v hv ↦ by
      change ‖emb.pushCoord ψ v‖ ^ (2 : ENNReal).toReal = 0
      rw [emb.pushCoord_apply_notMem ψ hv, norm_zero, h2]
      norm_num)]
  rwa [hcomp]

/-- Canonical Hilbert-space linear isometry `G₁.NodeHilbert →ₗᵢ[ℂ] G₂.NodeHilbert` induced by a
causal embedding `emb : CausalEmbedding G₁ G₂`. -/
noncomputable def CausalEmbedding.nodeIsometry :
    G₁.NodeHilbert →ₗᵢ[ℂ] G₂.NodeHilbert where
  toFun ψ := ⟨emb.pushCoord ψ, memℓp_gen (emb.summable_pushCoord ψ)⟩
  map_add' ψ₁ ψ₂ := by
    classical
    ext v
    change emb.pushCoord (ψ₁ + ψ₂) v = emb.pushCoord ψ₁ v + emb.pushCoord ψ₂ v
    by_cases hv : v ∈ Set.range emb.nodeMap
    · rcases hv with ⟨u, rfl⟩
      simp [emb.pushCoord_apply_mem]
    · simp [emb.pushCoord_apply_notMem _ hv]
  map_smul' c ψ := by
    classical
    ext v
    change emb.pushCoord (c • ψ) v = c * emb.pushCoord ψ v
    by_cases hv : v ∈ Set.range emb.nodeMap
    · rcases hv with ⟨u, rfl⟩
      simp [emb.pushCoord_apply_mem]
    · simp [emb.pushCoord_apply_notMem _ hv]
  norm_map' ψ := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    have htsum :
        ∑' v : G₂.Node, ‖emb.pushCoord ψ v‖ ^ (2 : ENNReal).toReal =
          ∑' u : G₁.Node, ‖ψ u‖ ^ (2 : ENNReal).toReal := by
      have h1 := Function.Injective.tsum_eq emb.nodeMap.injective
        (f := fun v : G₂.Node ↦ ‖emb.pushCoord ψ v‖ ^ (2 : ENNReal).toReal)
        (fun v hv ↦ by
          by_contra hnot
          apply hv
          change ‖emb.pushCoord ψ v‖ ^ (2 : ENNReal).toReal = 0
          rw [emb.pushCoord_apply_notMem ψ hnot, norm_zero, h2]
          norm_num)
      rw [← h1]
      refine tsum_congr fun u ↦ ?_
      rw [emb.pushCoord_apply_mem]
    exact htsum

@[simp]
theorem CausalEmbedding.nodeIsometry_nodeKet (u : G₁.Node) :
    emb.nodeIsometry (G₁.nodeKet u) = G₂.nodeKet (emb.nodeMap u) := by
  classical
  ext v
  change emb.pushCoord (G₁.nodeKet u) v = G₂.nodeKet (emb.nodeMap u) v
  by_cases hv : v ∈ Set.range emb.nodeMap
  · rcases hv with ⟨a, rfl⟩
    rw [emb.pushCoord_apply_mem, nodeKet_apply, nodeKet_apply]
    by_cases ha : a = u
    · subst ha; simp
    · have hne : emb.nodeMap a ≠ emb.nodeMap u := fun h ↦ ha (emb.nodeMap.injective h)
      simp [ha, hne]
  · rw [emb.pushCoord_apply_notMem _ hv, nodeKet_apply]
    have hne : v ≠ emb.nodeMap u := fun h ↦ hv ⟨u, h.symm⟩
    simp [hne]

/-- Continuous linear map underlying `emb.nodeIsometry`. -/
noncomputable def CausalEmbedding.nodeIsometryCLM : G₁.NodeHilbert →L[ℂ] G₂.NodeHilbert :=
  emb.nodeIsometry.toContinuousLinearMap

theorem CausalEmbedding.adjoint_comp_nodeIsometryCLM :
    ContinuousLinearMap.adjoint emb.nodeIsometryCLM ∘L emb.nodeIsometryCLM = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  refine ext_inner_left ℂ fun φ ↦ ?_
  change ⟪φ, ContinuousLinearMap.adjoint emb.nodeIsometryCLM (emb.nodeIsometry ψ)⟫_ℂ = ⟪φ, ψ⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact emb.nodeIsometry.inner_map_map φ ψ

theorem CausalEmbedding.adjoint_nodeIsometryCLM_apply (φ : G₂.NodeHilbert) (u : G₁.Node) :
    ContinuousLinearMap.adjoint emb.nodeIsometryCLM φ u = φ (emb.nodeMap u) := by
  rw [← G₁.inner_nodeKet_left, ContinuousLinearMap.adjoint_inner_right,
    show emb.nodeIsometryCLM (G₁.nodeKet u) = G₂.nodeKet (emb.nodeMap u) from
      emb.nodeIsometry_nodeKet u,
    G₂.inner_nodeKet_left]

theorem CausalEmbedding.nodeIsometryCLM_comp_adjoint :
    emb.nodeIsometryCLM ∘L ContinuousLinearMap.adjoint emb.nodeIsometryCLM =
      G₂.regionProj (Set.range emb.nodeMap) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  ext v
  change emb.pushCoord (ContinuousLinearMap.adjoint emb.nodeIsometryCLM φ) v =
    G₂.regionProj (Set.range emb.nodeMap) φ v
  rw [regionProj_apply]
  by_cases hv : v ∈ Set.range emb.nodeMap
  · rcases hv with ⟨u, rfl⟩
    rw [emb.pushCoord_apply_mem, emb.adjoint_nodeIsometryCLM_apply]
    simp
  · rw [emb.pushCoord_apply_notMem _ hv]
    simp [hv]

/-- Isometric non-unital `⋆`-algebra embedding `T ↦ V ∘L T ∘L V†` from `B(ℓ²(G₁.Node))` into
`B(ℓ²(G₂.Node))` induced by a causal embedding `emb : CausalEmbedding G₁ G₂`. -/
noncomputable def CausalEmbedding.pushOp :
    (G₁.NodeHilbert →L[ℂ] G₁.NodeHilbert) →⋆ₙₐ[ℂ] (G₂.NodeHilbert →L[ℂ] G₂.NodeHilbert) where
  toFun T := emb.nodeIsometryCLM ∘L T ∘L ContinuousLinearMap.adjoint emb.nodeIsometryCLM
  map_zero' := by simp
  map_add' T₁ T₂ := by
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    simp
  map_smul' c T := by
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    simp
  map_mul' T₁ T₂ := by
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    symm
    change emb.nodeIsometryCLM (T₁ ((ContinuousLinearMap.adjoint emb.nodeIsometryCLM ∘L
      emb.nodeIsometryCLM) (T₂ (ContinuousLinearMap.adjoint emb.nodeIsometryCLM φ)))) = _
    rw [emb.adjoint_comp_nodeIsometryCLM]
    rfl
  map_star' T := by
    symm
    change ContinuousLinearMap.adjoint
      (emb.nodeIsometryCLM ∘L T ∘L ContinuousLinearMap.adjoint emb.nodeIsometryCLM) = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
    rfl

theorem CausalEmbedding.norm_pushOp (T : G₁.NodeHilbert →L[ℂ] G₁.NodeHilbert) :
    ‖emb.pushOp T‖ = ‖T‖ := by
  have hV : ‖emb.nodeIsometryCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ψ ↦ by
      change ‖emb.nodeIsometry ψ‖ ≤ 1 * ‖ψ‖
      rw [emb.nodeIsometry.norm_map, one_mul]
  have hVadj : ‖ContinuousLinearMap.adjoint emb.nodeIsometryCLM‖ ≤ 1 := by
    rwa [ContinuousLinearMap.adjoint.norm_map]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun φ ↦ ?_
    change ‖emb.nodeIsometry (T (ContinuousLinearMap.adjoint emb.nodeIsometryCLM φ))‖ ≤ ‖T‖ * ‖φ‖
    rw [emb.nodeIsometry.norm_map]
    calc
      ‖T (ContinuousLinearMap.adjoint emb.nodeIsometryCLM φ)‖
        ≤ ‖T‖ * ‖ContinuousLinearMap.adjoint emb.nodeIsometryCLM φ‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖ContinuousLinearMap.adjoint emb.nodeIsometryCLM‖ * ‖φ‖) :=
          mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.adjoint emb.nodeIsometryCLM).le_opNorm φ) (norm_nonneg T)
      _ ≤ ‖T‖ * (1 * ‖φ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hVadj (norm_nonneg φ)) (norm_nonneg T)
      _ = ‖T‖ * ‖φ‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (emb.pushOp T)) fun ψ ↦ ?_
    have hEq : emb.pushOp T (emb.nodeIsometry ψ) = emb.nodeIsometry (T ψ) := by
      change emb.nodeIsometry (T ((ContinuousLinearMap.adjoint emb.nodeIsometryCLM ∘L
        emb.nodeIsometryCLM) ψ)) = _
      rw [emb.adjoint_comp_nodeIsometryCLM]
      rfl
    calc
      ‖T ψ‖ = ‖emb.nodeIsometry (T ψ)‖ := (emb.nodeIsometry.norm_map _).symm
      _ = ‖emb.pushOp T (emb.nodeIsometry ψ)‖ := by rw [hEq]
      _ ≤ ‖emb.pushOp T‖ * ‖emb.nodeIsometry ψ‖ := (emb.pushOp T).le_opNorm _
      _ = ‖emb.pushOp T‖ * ‖ψ‖ := by rw [emb.nodeIsometry.norm_map]

@[simp]
theorem CausalEmbedding.pushOp_nodeMatrixUnit (u v : G₁.Node) :
    emb.pushOp (G₁.nodeMatrixUnit u v) = G₂.nodeMatrixUnit (emb.nodeMap u) (emb.nodeMap v) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  change emb.nodeIsometry (G₁.nodeMatrixUnit u v
    (ContinuousLinearMap.adjoint emb.nodeIsometryCLM φ)) = _
  rw [nodeMatrixUnit_apply, nodeMatrixUnit_apply, emb.adjoint_nodeIsometryCLM_apply,
    map_smul, emb.nodeIsometry_nodeKet]

@[simp]
theorem CausalEmbedding.pushOp_nodeProj (u : G₁.Node) :
    emb.pushOp (G₁.nodeProj u) = G₂.nodeProj (emb.nodeMap u) :=
  emb.pushOp_nodeMatrixUnit u u

@[simp]
theorem CausalEmbedding.pushOp_channelOp (e : G₁.Channel) :
    emb.pushOp (G₁.channelOp e) = G₂.channelOp (emb.channelMap e) := by
  rw [channelOp, channelOp, emb.src_comm, emb.tgt_comm, emb.pushOp_nodeMatrixUnit]

end EmbeddingOperators

end CausalEmbeddings

section InductiveLimits

variable (G : DirectedMultigraph.{u})

/-- An ascending sequence of node regions `R_0 ⊆ R_1 ⊆ ⋯` exhausting `G.Node`. -/
structure ExhaustingChain where
  region : ℕ → Set G.Node
  mono : ∀ k : ℕ, region k ⊆ region (k + 1)
  cover : ⋃ k : ℕ, region k = Set.univ

theorem ExhaustingChain.mono_le {G : DirectedMultigraph.{u}} (chain : G.ExhaustingChain)
    {j k : ℕ} (h : j ≤ k) :
    chain.region j ⊆ chain.region k := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (chain.mono _)

theorem ExhaustingChain.exists_mem {G : DirectedMultigraph.{u}} (chain : G.ExhaustingChain)
    (u : G.Node) :
    ∃ k : ℕ, u ∈ chain.region k := by
  have hu : u ∈ ⋃ k : ℕ, chain.region k := by rw [chain.cover]; trivial
  exact Set.mem_iUnion.mp hu

/-- Along any exhausting chain of regions, the directed supremum of the local `⋆`-subalgebras
recovers the full-space regional `⋆`-algebra `G.regionAlgebra Set.univ`. -/
theorem iSup_regionAlgebra_eq_univ (chain : G.ExhaustingChain) :
    (⨆ k : ℕ, G.regionAlgebra (chain.region k)) = G.regionAlgebra Set.univ := by
  apply le_antisymm
  · exact iSup_le fun k ↦ G.regionAlgebra_mono (Set.subset_univ _)
  · rw [regionAlgebra, StarAlgebra.adjoin_le_iff]
    rintro _ (⟨u, _, rfl⟩ | ⟨e, _, _, rfl⟩)
    · obtain ⟨k, hk⟩ := chain.exists_mem u
      exact le_iSup (fun j ↦ G.regionAlgebra (chain.region j)) k
        (G.nodeProj_mem_regionAlgebra hk)
    · obtain ⟨k₁, hk₁⟩ := chain.exists_mem (G.src e)
      obtain ⟨k₂, hk₂⟩ := chain.exists_mem (G.tgt e)
      let k := max k₁ k₂
      have hsrc : G.src e ∈ chain.region k := chain.mono_le (le_max_left k₁ k₂) hk₁
      have htgt : G.tgt e ∈ chain.region k := chain.mono_le (le_max_right k₁ k₂) hk₂
      exact le_iSup (fun j ↦ G.regionAlgebra (chain.region j)) k
        (G.channelOp_mem_regionAlgebra hsrc htgt)

/-- The global `LocalChannelAlgebra G` embeds into the inductive supremum of any exhausting chain
of regional `⋆`-subalgebras. -/
theorem localChannelAlgebra_le_iSup_regionAlgebra (chain : G.ExhaustingChain) :
    G.LocalChannelAlgebra ≤ ⨆ k : ℕ, G.regionAlgebra (chain.region k) := by
  rw [G.iSup_regionAlgebra_eq_univ chain]
  exact G.localChannelAlgebra_le_regionAlgebra_univ

/-- The norm closure of the directed supremum `⨆ k, G.regionCStar (R_k)` along any exhausting chain
recovers `G.regionCStar Set.univ` and contains `G.LocalChannelCStar`. -/
theorem topologicalClosure_iSup_regionCStar_eq_univ (chain : G.ExhaustingChain) :
    (⨆ k : ℕ, G.regionCStar (chain.region k)).topologicalClosure = G.regionCStar Set.univ := by
  apply le_antisymm
  · have hle : (⨆ k : ℕ, G.regionCStar (chain.region k)) ≤ G.regionCStar Set.univ :=
      iSup_le fun k ↦ G.regionCStar_mono (Set.subset_univ _)
    exact fun _ hx ↦ closure_minimal (fun _ ha ↦ hle ha)
      (G.regionAlgebra Set.univ).isClosed_topologicalClosure hx
  · have hsub : G.regionAlgebra Set.univ ≤ ⨆ k : ℕ, G.regionCStar (chain.region k) := by
      rw [← G.iSup_regionAlgebra_eq_univ chain]
      exact iSup_mono fun k ↦ (G.regionAlgebra (chain.region k)).le_topologicalClosure
    exact fun _ hx ↦ closure_minimal
      (fun _ ha ↦ (⨆ k : ℕ, G.regionCStar (chain.region k)).le_topologicalClosure (hsub ha))
      (⨆ k : ℕ, G.regionCStar (chain.region k)).isClosed_topologicalClosure hx

end InductiveLimits

section AsymptoticTracialDegeneration

variable (G : DirectedMultigraph.{u})

/-- Along any positive tracial linear functional `τ` on `LocalChannelAlgebra G`, every pair of
nodes in a non-trivial weakly connected component receives identical tracial weight. -/
theorem tracial_nodeProj_eq_of_weaklyConnected {τ : G.LocalChannelAlgebra →ₗ[ℂ] ℂ}
    (htr : ∀ a b : G.LocalChannelAlgebra, τ (a * b) = τ (b * a))
    {u v : G.Node} (hconn : G.WeaklyConnected u v) (hne : u ≠ v) :
    τ ⟨G.nodeProj u, (G.nodeProj_mem_localChannelAlgebra_of_weaklyConnected_ne hconn hne).1⟩ =
      τ ⟨G.nodeProj v,
        (G.nodeProj_mem_localChannelAlgebra_of_weaklyConnected_ne hconn hne).2⟩ := by
  have hstep : ∀ {a b : G.Node}, (G.Adj a b ∨ G.Adj b a) →
      ∀ (ha : G.nodeProj a ∈ G.LocalChannelAlgebra) (hb : G.nodeProj b ∈ G.LocalChannelAlgebra),
        τ ⟨G.nodeProj a, ha⟩ = τ ⟨G.nodeProj b, hb⟩ := by
    intro a b hab ha hb
    rcases hab with ⟨e, hsrc, htgt⟩ | ⟨e, hsrc, htgt⟩
    · have h1 : (⟨G.nodeProj a, ha⟩ : G.LocalChannelAlgebra) =
          G.channelElem e * star (G.channelElem e) := by
        apply Subtype.ext
        change G.nodeProj a = G.channelOp e * star (G.channelOp e)
        rw [G.channelOp_mul_star_channelOp, hsrc]
      have h2 : (⟨G.nodeProj b, hb⟩ : G.LocalChannelAlgebra) =
          star (G.channelElem e) * G.channelElem e := by
        apply Subtype.ext
        change G.nodeProj b = star (G.channelOp e) * G.channelOp e
        rw [G.star_channelOp_mul_channelOp, htgt]
      rw [h1, h2, htr]
    · have h1 : (⟨G.nodeProj b, hb⟩ : G.LocalChannelAlgebra) =
          G.channelElem e * star (G.channelElem e) := by
        apply Subtype.ext
        change G.nodeProj b = G.channelOp e * star (G.channelOp e)
        rw [G.channelOp_mul_star_channelOp, hsrc]
      have h2 : (⟨G.nodeProj a, ha⟩ : G.LocalChannelAlgebra) =
          star (G.channelElem e) * G.channelElem e := by
        apply Subtype.ext
        change G.nodeProj a = star (G.channelOp e) * G.channelOp e
        rw [G.star_channelOp_mul_channelOp, htgt]
      rw [h1, h2, htr]
  have hind : ∀ {a b : G.Node} (h : G.WeaklyConnected a b)
      (ha : G.nodeProj a ∈ G.LocalChannelAlgebra) (hb : G.nodeProj b ∈ G.LocalChannelAlgebra),
      τ ⟨G.nodeProj a, ha⟩ = τ ⟨G.nodeProj b, hb⟩ := by
    intro a b h
    induction h with
    | rel p q hpq => exact hstep hpq
    | refl p => intro ha hb; rfl
    | symm p q _ ih => intro hp hq; exact (ih hq hp).symm
    | trans p q r hpq hqr ih1 ih2 =>
      intro hp hr
      by_cases hpq_eq : p = q
      · subst hpq_eq; exact ih2 hp hr
      · have hq : G.nodeProj q ∈ G.LocalChannelAlgebra :=
          (G.nodeProj_mem_localChannelAlgebra_of_weaklyConnected_ne hpq hpq_eq).2
        exact (ih1 hp hq).trans (ih2 hq hr)
  exact hind hconn _ _

/-- Quantitative finite-stage tracial decay: for any positive tracial functional `τ` on
`LocalChannelAlgebra G` and any finite non-empty subset `S` inside the weakly connected component
of a channel-incident node `u₀`, `(τ P_{u₀}).re ≤ (τ 1).re / |S|`. -/
theorem tracial_nodeProj_re_le_div_card {τ : G.LocalChannelAlgebra →ₗ[ℂ] ℂ}
    (hpos : ∀ a : G.LocalChannelAlgebra, (0 : ℂ) ≤ τ (star a * a))
    (htr : ∀ a b : G.LocalChannelAlgebra, τ (a * b) = τ (b * a))
    {u₀ : G.Node} (hu₀ : G.nodeProj u₀ ∈ G.LocalChannelAlgebra)
    {S : Finset G.Node} (hSne : S.Nonempty)
    (hS : ∀ u ∈ S, G.WeaklyConnected u₀ u) :
    (τ ⟨G.nodeProj u₀, hu₀⟩).re ≤ (τ 1).re / (S.card : ℝ) := by
  have hmem : ∀ u ∈ S, G.nodeProj u ∈ G.LocalChannelAlgebra := by
    intro u hu
    by_cases heq : u₀ = u
    · exact heq ▸ hu₀
    · exact (G.nodeProj_mem_localChannelAlgebra_of_weaklyConnected_ne (hS u hu) heq).2
  have hsum_mem : (∑ u ∈ S, G.nodeProj u) ∈ G.LocalChannelAlgebra :=
    sum_mem fun u hu ↦ hmem u hu
  let P_S : G.LocalChannelAlgebra := ⟨∑ u ∈ S, G.nodeProj u, hsum_mem⟩
  have hdiff_nonneg : (0 : ℂ) ≤ τ (1 - P_S) := by
    have hsq : 1 - P_S = star (1 - P_S) * (1 - P_S) := by
      apply Subtype.ext
      exact G.one_sub_sum_nodeProj_eq_star_mul_self S
    rw [hsq]
    exact hpos (1 - P_S)
  have hre_le : (τ P_S).re ≤ (τ 1).re := by
    have hre := (Complex.le_def.mp hdiff_nonneg).1
    rw [map_sub, Complex.sub_re, Complex.zero_re] at hre
    linarith
  have hPS_eq : τ P_S = (S.card : ℂ) * τ ⟨G.nodeProj u₀, hu₀⟩ := by
    have hval :
        P_S = ∑ u ∈ S.attach, (⟨G.nodeProj u.1, hmem u.1 u.2⟩ : G.LocalChannelAlgebra) := by
      apply Subtype.ext
      push_cast
      exact (Finset.sum_attach S fun u ↦ G.nodeProj u).symm
    rw [hval, map_sum]
    have hcongr : ∀ u ∈ S.attach,
        τ ⟨G.nodeProj u.1, hmem u.1 u.2⟩ = τ ⟨G.nodeProj u₀, hu₀⟩ := by
      intro u _
      by_cases heq : u₀ = u.1
      · subst heq; rfl
      · exact (G.tracial_nodeProj_eq_of_weaklyConnected htr (hS u.1 u.2) heq).symm
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have hmul_le : (S.card : ℝ) * (τ ⟨G.nodeProj u₀, hu₀⟩).re ≤ (τ 1).re := by
    rw [hPS_eq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero] at hre_le
    exact hre_le
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  rw [le_div_iff₀ hSpos, mul_comm]
  exact hmul_le

end AsymptoticTracialDegeneration

end DirectedMultigraph
