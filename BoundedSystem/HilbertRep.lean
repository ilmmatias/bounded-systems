module

public import BoundedSystem.Infinite
public import BoundedSystem.GNS
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.StarSubalgebra

/-!
This module extends the operator-algebraic theory of bounded systems `B = [(N, E, s, t)]_≅` to any
arbitrary non-finite acyclic directed multigraph:

* Equipped with orthonormal basis kets `nodeKet G u = lp.single 2 u 1` and rank-1 partial isometries
  (matrix units) `nodeMatrixUnit G u v = rankOne ℂ (nodeKet G u) (nodeKet G v)` satisfying
  `E_{u₁,v₁} * E_{u₂,v₂} = δ_{v₁,u₂} E_{u₁,v₂}`, `(E_{u,v})† = E_{v,u}`, and `‖E_{u,v}‖ = 1`.
* Every channel `e : G.Channel` defines a norm-1 partial isometry unconditionally (requiring no
  local finiteness or bounded degree). By Axiom 5 (acyclicity), `T_e ^ 2 = 0`,
  `T_e† * T_e = E_{tgt e, tgt e} ≠ E_{src e, src e} = T_e * T_e†`, and `T_e` is an explicit
  commutator `T_e = (T_e * T_e†) * T_e - T_e * (T_e * T_e†)`.
* `nodeRep : PathAlgebra ℂ G →ₙₐ[ℂ] (NodeHilbert G →L[ℂ] NodeHilbert G)` sending
  `nodeIdem u ↦ E_{u,u}` and `channelGen e ↦ T_e`. Every positive-length element
  `x ∈ posWalkIdeal ℂ G` maps to a nilpotent operator (`IsNilpotent (nodeRep x)`), so
  `1 - nodeRep x` is unconditionally invertible in `B(ℓ²(G.Node))` with inverse
  `1 + nodeRep (retardedQuasiInv x)`.
* On `infiniteStarGraph`, the partial channel sums `∑_{n < N} T_{e_n}` have operator norm `≥ √N`
  (`infiniteStarGraph_partial_sum_norm_ge_sqrt`), proving rigorously that a single bounded global
  adjacency operator does not exist without a bounded-degree hypothesis.
* `IsMulCommutative (LocalChannelAlgebra G) ↔ IsEmpty G.Channel` (and identically for
  `LocalChannelCStar G`).
* Every unital `⋆`-character vanishes on all `T_e`.
* For every positive tracial functional `τ` on `LocalChannelAlgebra G` (or `LocalChannelCStar G`),
  `τ(T_e) = 0`, `τ(E_{u,u}) = τ(E_{v,v})` along every channel, and whenever a weakly connected
  component is infinite, `τ(E_{u,u}) = 0` and `τ(T_e† * T_e) = 0` on that entire component, proving
  that no faithful tracial state exists on any bounded system containing an infinite weakly
  connected component (e.g., `intChain` or `infiniteStarGraph`), in sharp contrast with the finite
  case.
* Every multigraph isomorphism `φ : G₁ ≅ G₂` induces a unitary equivalence
  `isoUnitary φ : NodeHilbert G₁ ≃ₗᵢ[ℂ] NodeHilbert G₂` intertwining all operators and inducing
  canonical `⋆`-isomorphisms on `LocalChannelAlgebra` and `LocalChannelCStar`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Finset

universe u

namespace DirectedMultigraph

section NodeHilbertSpace

variable (G : DirectedMultigraph.{u})

/-- Canonical node Hilbert space `ℓ²(G.Node, ℂ)` attached to an arbitrary
directed multigraph `G`. -/
abbrev NodeHilbert : Type u :=
  lp (fun _ : G.Node ↦ ℂ) 2

/-- Orthonormal basis ket `|u⟩ = lp.single 2 u 1` at node `u : G.Node`. -/
noncomputable def nodeKet (u : G.Node) : G.NodeHilbert :=
  letI := Classical.decEq G.Node
  lp.single 2 u (1 : ℂ)

theorem nodeKet_apply (u v : G.Node) :
    G.nodeKet u v = letI := Classical.decEq G.Node; if v = u then (1 : ℂ) else 0 := by
  classical
  unfold nodeKet
  rw [lp.single_apply, Pi.single_apply]

theorem inner_nodeKet_left (u : G.Node) (ψ : G.NodeHilbert) :
    ⟪G.nodeKet u, ψ⟫_ℂ = ψ u := by
  classical
  unfold nodeKet
  rw [lp.inner_single_left]
  simp

theorem inner_nodeKet_right (u : G.Node) (ψ : G.NodeHilbert) :
    ⟪ψ, G.nodeKet u⟫_ℂ = star (ψ u) := by
  classical
  unfold nodeKet
  rw [lp.inner_single_right]
  simp

theorem inner_nodeKet_nodeKet (u v : G.Node) :
    ⟪G.nodeKet u, G.nodeKet v⟫_ℂ =
      letI := Classical.decEq G.Node; if u = v then (1 : ℂ) else 0 := by
  rw [inner_nodeKet_left, nodeKet_apply]

@[simp]
theorem inner_nodeKet_self (u : G.Node) : ⟪G.nodeKet u, G.nodeKet u⟫_ℂ = 1 := by
  rw [inner_nodeKet_nodeKet]
  simp

@[simp]
theorem norm_nodeKet (u : G.Node) : ‖G.nodeKet u‖ = 1 := by
  have hinner : ⟪G.nodeKet u, G.nodeKet u⟫_ℂ = 1 := G.inner_nodeKet_self u
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖G.nodeKet u‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_one]
    exact hinner
  nlinarith [norm_nonneg (G.nodeKet u)]

theorem inner_nodeKet_of_ne {u v : G.Node} (h : u ≠ v) :
    ⟪G.nodeKet u, G.nodeKet v⟫_ℂ = 0 := by
  rw [inner_nodeKet_nodeKet]
  simp [h]

/-- Rank-1 matrix unit `E_{u,v} = |u⟩⟨v|` on `NodeHilbert G`, mapping `ψ ↦ ψ(v) • |u⟩`. -/
noncomputable def nodeMatrixUnit (u v : G.Node) : G.NodeHilbert →L[ℂ] G.NodeHilbert :=
  InnerProductSpace.rankOne ℂ (G.nodeKet u) (G.nodeKet v)

/-- Rank-1 orthogonal projection `P_u = |u⟩⟨u|` onto node `u`. -/
noncomputable def nodeProj (u : G.Node) : G.NodeHilbert →L[ℂ] G.NodeHilbert :=
  G.nodeMatrixUnit u u

/-- Bounded rank-1 channel partial isometry `T_e = E_{src e, tgt e}` associated to a single channel
`e : G.Channel`. -/
noncomputable def channelOp (e : G.Channel) : G.NodeHilbert →L[ℂ] G.NodeHilbert :=
  G.nodeMatrixUnit (G.src e) (G.tgt e)

@[simp]
theorem nodeMatrixUnit_apply (u v : G.Node) (ψ : G.NodeHilbert) :
    G.nodeMatrixUnit u v ψ = ψ v • G.nodeKet u := by
  rw [nodeMatrixUnit, InnerProductSpace.rankOne_apply, inner_nodeKet_left]

@[simp]
theorem norm_nodeMatrixUnit (u v : G.Node) : ‖G.nodeMatrixUnit u v‖ = 1 := by
  rw [nodeMatrixUnit, InnerProductSpace.norm_rankOne, norm_nodeKet, norm_nodeKet, mul_one]

@[simp]
theorem norm_channelOp (e : G.Channel) : ‖G.channelOp e‖ = 1 :=
  G.norm_nodeMatrixUnit (G.src e) (G.tgt e)

@[simp]
theorem star_nodeMatrixUnit (u v : G.Node) :
    star (G.nodeMatrixUnit u v) = G.nodeMatrixUnit v u := by
  change ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ (G.nodeKet u) (G.nodeKet v)) = _
  exact InnerProductSpace.adjoint_rankOne (G.nodeKet u) (G.nodeKet v)

@[simp]
theorem star_nodeProj (u : G.Node) : star (G.nodeProj u) = G.nodeProj u :=
  G.star_nodeMatrixUnit u u

theorem isSelfAdjoint_nodeProj (u : G.Node) : IsSelfAdjoint (G.nodeProj u) :=
  G.star_nodeProj u

theorem nodeMatrixUnit_mul (u₁ v₁ u₂ v₂ : G.Node) :
    G.nodeMatrixUnit u₁ v₁ * G.nodeMatrixUnit u₂ v₂ =
      letI := Classical.decEq G.Node
      if v₁ = u₂ then G.nodeMatrixUnit u₁ v₂ else 0 := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  change G.nodeMatrixUnit u₁ v₁ (G.nodeMatrixUnit u₂ v₂ ψ) = _
  rw [nodeMatrixUnit_apply, nodeMatrixUnit_apply]
  by_cases h : v₁ = u₂
  · subst h
    simp [nodeKet_apply]
  · simp [h, nodeKet_apply]

@[simp]
theorem nodeMatrixUnit_mul_match (u v w : G.Node) :
    G.nodeMatrixUnit u v * G.nodeMatrixUnit v w = G.nodeMatrixUnit u w := by
  simp [nodeMatrixUnit_mul]

theorem nodeMatrixUnit_mul_of_ne {u₁ v₁ u₂ v₂ : G.Node} (h : v₁ ≠ u₂) :
    G.nodeMatrixUnit u₁ v₁ * G.nodeMatrixUnit u₂ v₂ = 0 := by
  simp [nodeMatrixUnit_mul, h]

@[simp]
theorem nodeProj_mul_self (u : G.Node) : G.nodeProj u * G.nodeProj u = G.nodeProj u :=
  G.nodeMatrixUnit_mul_match u u u

theorem nodeProj_mul_of_ne {u v : G.Node} (h : u ≠ v) :
    G.nodeProj u * G.nodeProj v = 0 :=
  G.nodeMatrixUnit_mul_of_ne h

theorem nodeProj_ne_zero (u : G.Node) : G.nodeProj u ≠ 0 := by
  intro h
  have hnorm := congrArg norm h
  rw [nodeProj, norm_nodeMatrixUnit, norm_zero] at hnorm
  norm_num at hnorm

theorem nodeProj_ne_nodeProj {u v : G.Node} (h : u ≠ v) : G.nodeProj u ≠ G.nodeProj v := by
  intro heq
  have h1 := congrArg (fun T : G.NodeHilbert →L[ℂ] G.NodeHilbert ↦ T (G.nodeKet u)) heq
  simp only [nodeProj, nodeMatrixUnit_apply, nodeKet_apply, ite_true, one_smul] at h1
  have hu : (letI := Classical.decEq G.Node; if v = u then (1 : ℂ) else 0) = 0 := by
    simp [Ne.symm h]
  rw [hu, zero_smul] at h1
  have hnorm := congrArg norm h1
  rw [norm_nodeKet, norm_zero] at hnorm
  norm_num at hnorm

@[simp]
theorem star_channelOp_mul_channelOp (e : G.Channel) :
    star (G.channelOp e) * G.channelOp e = G.nodeProj (G.tgt e) := by
  rw [channelOp, star_nodeMatrixUnit, nodeMatrixUnit_mul_match, nodeProj]

@[simp]
theorem channelOp_mul_star_channelOp (e : G.Channel) :
    G.channelOp e * star (G.channelOp e) = G.nodeProj (G.src e) := by
  rw [channelOp, star_nodeMatrixUnit, nodeMatrixUnit_mul_match, nodeProj]

/-- Symmetrized link operator `(u, l, v) + (v, l, u) = T_e + T_e†` summing both orientations of a
channel `e` without privileging source over target. -/
noncomputable def channelSymOp (e : G.Channel) : G.NodeHilbert →L[ℂ] G.NodeHilbert :=
  G.channelOp e + star (G.channelOp e)

/-- Signed edge-addition flux operator `(u, l, v) - (v, l, u) = T_e - T_e†`, conjugate to endpoint
reflection under the `+1 ↔ -1` flux-sign symmetry. -/
noncomputable def channelFluxOp (e : G.Channel) : G.NodeHilbert →L[ℂ] G.NodeHilbert :=
  G.channelOp e - star (G.channelOp e)

@[simp]
theorem star_channelSymOp (e : G.Channel) :
    star (G.channelSymOp e) = G.channelSymOp e := by
  simp [channelSymOp, add_comm]

@[simp]
theorem star_channelFluxOp (e : G.Channel) :
    star (G.channelFluxOp e) = -G.channelFluxOp e := by
  simp [channelFluxOp, neg_sub]

/-- Global edge reversal `G ↦ G.op` leaves the symmetrized link operator `T_e + T_e†` strictly
invariant. -/
@[simp]
theorem channelSymOp_op (e : G.Channel) :
    G.op.channelSymOp e = G.channelSymOp e := by
  change G.nodeMatrixUnit (G.tgt e) (G.src e) + star (G.nodeMatrixUnit (G.tgt e) (G.src e)) =
    G.nodeMatrixUnit (G.src e) (G.tgt e) + star (G.nodeMatrixUnit (G.src e) (G.tgt e))
  rw [star_nodeMatrixUnit, star_nodeMatrixUnit, add_comm]

/-- Global edge reversal `G ↦ G.op` acts on the signed flux operator `T_e - T_e†` as the conjugate
sign flip `+1 ↔ -1`. -/
@[simp]
theorem channelFluxOp_op (e : G.Channel) :
    G.op.channelFluxOp e = -G.channelFluxOp e := by
  change G.nodeMatrixUnit (G.tgt e) (G.src e) - star (G.nodeMatrixUnit (G.tgt e) (G.src e)) =
    -(G.nodeMatrixUnit (G.src e) (G.tgt e) - star (G.nodeMatrixUnit (G.src e) (G.tgt e)))
  rw [star_nodeMatrixUnit, star_nodeMatrixUnit, neg_sub]

/-- Adding the symmetrized link and signed flux operators recovers `2 • T_e`. -/
theorem channelSymOp_add_channelFluxOp (e : G.Channel) :
    G.channelSymOp e + G.channelFluxOp e = (2 : ℂ) • G.channelOp e := by
  rw [channelSymOp, channelFluxOp, two_smul]
  abel

/-- Subtracting the signed flux operator from the symmetrized link operator recovers `2 • T_e†`. -/
theorem channelSymOp_sub_channelFluxOp (e : G.Channel) :
    G.channelSymOp e - G.channelFluxOp e = (2 : ℂ) • star (G.channelOp e) := by
  rw [channelSymOp, channelFluxOp, two_smul]
  abel

/-- The imaginary flux generator `i • (T_e - T_e†)` is self-adjoint (`(i F_e)† = i F_e`). -/
theorem star_I_smul_channelFluxOp (e : G.Channel) :
    star (Complex.I • G.channelFluxOp e) = Complex.I • G.channelFluxOp e := by
  rw [star_smul, Complex.star_def, Complex.conj_I, star_channelFluxOp, smul_neg, neg_smul, neg_neg]

/-- Sum of pairwise orthogonal node projections over any finite node set `S` is a self-adjoint
idempotent projection (`(∑_{u ∈ S} P_u)^2 = ∑_{u ∈ S} P_u`). -/
theorem sum_nodeProj_mul_self (S : Finset G.Node) :
    (∑ u ∈ S, G.nodeProj u) * (∑ u ∈ S, G.nodeProj u) = ∑ u ∈ S, G.nodeProj u := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single u]
  · exact G.nodeProj_mul_self u
  · intro v _ hvu
    exact G.nodeProj_mul_of_ne (Ne.symm hvu)
  · intro hnot
    exact (hnot hu).elim

theorem star_sum_nodeProj (S : Finset G.Node) :
    star (∑ u ∈ S, G.nodeProj u) = ∑ u ∈ S, G.nodeProj u := by
  rw [star_sum]
  exact Finset.sum_congr rfl fun u _ ↦ G.star_nodeProj u

/-- `1 - ∑_{u ∈ S} P_u` is a self-adjoint idempotent, hence positive (`= Q† Q`). -/
theorem one_sub_sum_nodeProj_eq_star_mul_self (S : Finset G.Node) :
    (1 - ∑ u ∈ S, G.nodeProj u) =
      star (1 - ∑ u ∈ S, G.nodeProj u) * (1 - ∑ u ∈ S, G.nodeProj u) := by
  have hstar : star (1 - ∑ u ∈ S, G.nodeProj u) = 1 - ∑ u ∈ S, G.nodeProj u := by
    rw [star_sub, star_one, G.star_sum_nodeProj]
  rw [hstar, mul_sub, sub_mul, sub_mul, one_mul, mul_one, G.sum_nodeProj_mul_self]
  abel

end NodeHilbertSpace

section UnitaryCovariance

/-- Canonical unitary equivalence `ℓ²(α, ℂ) ≃ₗᵢ[ℂ] ℓ²(β, ℂ)` induced by any bijection `σ : α ≃ β`
via `(U_σ ψ)(b) = ψ(σ⁻¹(b))`. -/
noncomputable def lpTwoEquivUnitary {α β : Type u} (σ : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun ψ :=
    ⟨fun b ↦ ψ (σ.symm b), by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      exact memℓp_gen ((Equiv.summable_iff σ.symm).mpr ((memℓp_gen_iff hp).mp (lp.memℓp ψ)))⟩
  invFun φ :=
    ⟨fun a ↦ φ (σ a), by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      exact memℓp_gen ((Equiv.summable_iff σ).mpr ((memℓp_gen_iff hp).mp (lp.memℓp φ)))⟩
  left_inv ψ := by
    ext a
    exact congrArg (fun x ↦ ψ x) (σ.symm_apply_apply a)
  right_inv φ := by
    ext b
    exact congrArg (fun x ↦ φ x) (σ.apply_symm_apply b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    exact Equiv.tsum_eq σ.symm (fun a ↦ ‖ψ a‖ ^ (2 : ENNReal).toReal)

@[simp]
theorem lpTwoEquivUnitary_apply {α β : Type u} (σ : α ≃ β) (ψ : lp (fun _ : α ↦ ℂ) 2) (b : β) :
    lpTwoEquivUnitary σ ψ b = ψ (σ.symm b) :=
  rfl

@[simp]
theorem lpTwoEquivUnitary_symm_apply {α β : Type u} (σ : α ≃ β)
    (φ : lp (fun _ : β ↦ ℂ) 2) (a : α) :
    (lpTwoEquivUnitary σ).symm φ a = φ (σ a) :=
  rfl

/-- Canonical unitary equivalence `NodeHilbert G₁ ≃ₗᵢ[ℂ] NodeHilbert G₂` induced by a multigraph
isomorphism `φ : G₁ ≅ G₂`. -/
noncomputable def Iso.nodeUnitary {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) :
    G₁.NodeHilbert ≃ₗᵢ[ℂ] G₂.NodeHilbert :=
  lpTwoEquivUnitary φ.nodeEquiv

@[simp]
theorem Iso.nodeUnitary_nodeKet {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) (u : G₁.Node) :
    φ.nodeUnitary (G₁.nodeKet u) = G₂.nodeKet (φ.nodeEquiv u) := by
  classical
  ext v
  rw [Iso.nodeUnitary, lpTwoEquivUnitary_apply, nodeKet_apply, nodeKet_apply]
  by_cases h : φ.nodeEquiv.symm v = u
  · have hv : v = φ.nodeEquiv u := (φ.nodeEquiv.symm_apply_eq).mp h
    simp [hv]
  · have hv : v ≠ φ.nodeEquiv u := fun heq ↦ h (by simp [heq])
    simp [h, hv]

@[simp]
theorem Iso.nodeUnitary_symm_nodeKet {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂)
    (v : G₂.Node) :
    φ.nodeUnitary.symm (G₂.nodeKet v) = G₁.nodeKet (φ.nodeEquiv.symm v) := by
  apply φ.nodeUnitary.injective
  rw [LinearIsometryEquiv.apply_symm_apply, Iso.nodeUnitary_nodeKet,
    Equiv.apply_symm_apply]

/-- Unitary conjugation `T ↦ U_φ ∘ T ∘ U_φ⁻¹` as a `⋆`-algebra isomorphism
`B(NodeHilbert G₁) ≃⋆ₐ[ℂ] B(NodeHilbert G₂)`. -/
noncomputable def Iso.conjOpEquiv {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) :
    (G₁.NodeHilbert →L[ℂ] G₁.NodeHilbert) ≃⋆ₐ[ℂ] (G₂.NodeHilbert →L[ℂ] G₂.NodeHilbert) where
  toFun T := φ.nodeUnitary.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    φ.nodeUnitary.symm.toContinuousLinearEquiv.toContinuousLinearMap
  invFun S := φ.nodeUnitary.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
    φ.nodeUnitary.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv T := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    simp
  right_inv S := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    simp
  map_mul' T₁ T₂ := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    simp
  map_add' T₁ T₂ := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    simp
  map_smul' c T := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    simp
  map_star' T := by
    have hadj : ContinuousLinearMap.adjoint
        (φ.nodeUnitary.toContinuousLinearEquiv.toContinuousLinearMap) =
        φ.nodeUnitary.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
      symm
      rw [ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      simpa using (φ.nodeUnitary.inner_map_map (φ.nodeUnitary.symm x) y).symm
    have hadj_symm : ContinuousLinearMap.adjoint
        (φ.nodeUnitary.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
        φ.nodeUnitary.toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [← hadj, ContinuousLinearMap.adjoint_adjoint]
    symm
    change ContinuousLinearMap.adjoint
      (φ.nodeUnitary.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        φ.nodeUnitary.symm.toContinuousLinearEquiv.toContinuousLinearMap) = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hadj, hadj_symm,
      ContinuousLinearMap.comp_assoc]
    rfl

theorem Iso.conjOpEquiv_isometry {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) :
    Isometry φ.conjOpEquiv := by
  refine AddMonoidHomClass.isometry_of_norm φ.conjOpEquiv fun T ↦ ?_
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ψ ↦ ?_
    change ‖φ.nodeUnitary (T (φ.nodeUnitary.symm ψ))‖ ≤ ‖T‖ * ‖ψ‖
    rw [φ.nodeUnitary.norm_map]
    calc
      ‖T (φ.nodeUnitary.symm ψ)‖ ≤ ‖T‖ * ‖φ.nodeUnitary.symm ψ‖ := T.le_opNorm _
      _ = ‖T‖ * ‖ψ‖ := by rw [φ.nodeUnitary.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (φ.conjOpEquiv T)) fun ψ ↦ ?_
    have hEq : φ.conjOpEquiv T (φ.nodeUnitary ψ) = φ.nodeUnitary (T ψ) := by
      change φ.nodeUnitary (T (φ.nodeUnitary.symm (φ.nodeUnitary ψ))) = _
      simp
    calc
      ‖T ψ‖ = ‖φ.nodeUnitary (T ψ)‖ := (φ.nodeUnitary.norm_map _).symm
      _ = ‖φ.conjOpEquiv T (φ.nodeUnitary ψ)‖ := by rw [hEq]
      _ ≤ ‖φ.conjOpEquiv T‖ * ‖φ.nodeUnitary ψ‖ := (φ.conjOpEquiv T).le_opNorm _
      _ = ‖φ.conjOpEquiv T‖ * ‖ψ‖ := by rw [φ.nodeUnitary.norm_map]

@[simp]
theorem Iso.conjOpEquiv_nodeMatrixUnit {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂)
    (u v : G₁.Node) :
    φ.conjOpEquiv (G₁.nodeMatrixUnit u v) =
      G₂.nodeMatrixUnit (φ.nodeEquiv u) (φ.nodeEquiv v) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  change φ.nodeUnitary (G₁.nodeMatrixUnit u v (φ.nodeUnitary.symm ψ)) = _
  rw [nodeMatrixUnit_apply, nodeMatrixUnit_apply, map_smul, Iso.nodeUnitary_nodeKet]
  rfl

@[simp]
theorem Iso.conjOpEquiv_nodeProj {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂) (u : G₁.Node) :
    φ.conjOpEquiv (G₁.nodeProj u) = G₂.nodeProj (φ.nodeEquiv u) :=
  φ.conjOpEquiv_nodeMatrixUnit u u

@[simp]
theorem Iso.conjOpEquiv_channelOp {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂)
    (e : G₁.Channel) :
    φ.conjOpEquiv (G₁.channelOp e) = G₂.channelOp (φ.channelEquiv e) := by
  rw [channelOp, channelOp, φ.src_comm, φ.tgt_comm, φ.conjOpEquiv_nodeMatrixUnit]

end UnitaryCovariance

section PathAlgebraRepresentation

variable (G : DirectedMultigraph.{u})

/-- Underlying map for `nodeRep` sending `PathAlgebra ℂ G` into `B(NodeHilbert G)`. -/
noncomputable def nodeRepFun (x : PathAlgebra ℂ G) : G.NodeHilbert →L[ℂ] G.NodeHilbert :=
  x.toFinsupp.sum fun w c ↦ c • G.nodeMatrixUnit w.1.1 w.1.2

theorem nodeRepFun_zero (G : DirectedMultigraph.{u}) : G.nodeRepFun 0 = 0 := by
  simp [nodeRepFun, PathAlgebra.toFinsupp_zero]

theorem nodeRepFun_add (G : DirectedMultigraph.{u}) (x y : PathAlgebra ℂ G) :
    G.nodeRepFun (x + y) = G.nodeRepFun x + G.nodeRepFun y := by
  unfold nodeRepFun
  rw [PathAlgebra.toFinsupp_add]
  exact Finsupp.sum_add_index'
    (fun w : G.TotalWalk ↦ zero_smul ℂ (G.nodeMatrixUnit w.1.1 w.1.2))
    (fun (w : G.TotalWalk) (c₁ c₂ : ℂ) ↦ add_smul c₁ c₂ (G.nodeMatrixUnit w.1.1 w.1.2))

theorem nodeRepFun_single (G : DirectedMultigraph.{u}) (w : G.TotalWalk) (c : ℂ) :
    G.nodeRepFun (PathAlgebra.single w c) = c • G.nodeMatrixUnit w.1.1 w.1.2 := by
  unfold nodeRepFun
  rw [PathAlgebra.toFinsupp_single]
  exact Finsupp.sum_single_index (zero_smul ℂ (G.nodeMatrixUnit w.1.1 w.1.2))

/-- Canonical non-unital `ℂ`-algebra representation of the quiver path algebra `PathAlgebra ℂ G` on
`NodeHilbert G = ℓ²(G.Node)`, sending every walk `u ⇝ v` to the rank-1 matrix unit `E_{u,v}`. -/
noncomputable def nodeRep :
    PathAlgebra ℂ G →ₙₐ[ℂ] (G.NodeHilbert →L[ℂ] G.NodeHilbert) where
  toFun := G.nodeRepFun
  map_zero' := nodeRepFun_zero G
  map_add' := nodeRepFun_add G
  map_smul' c x := by
    change G.nodeRepFun (c • x) = c • G.nodeRepFun x
    unfold nodeRepFun
    rw [PathAlgebra.toFinsupp_smul,
      Finsupp.sum_smul_index' (fun w : G.TotalWalk ↦ zero_smul ℂ (G.nodeMatrixUnit w.1.1 w.1.2)),
      Finsupp.smul_sum]
    refine Finsupp.sum_congr fun w _ ↦ ?_
    rw [smul_smul]
    rfl
  map_mul' x y := by
    induction x using PathAlgebra.induction_linear with
    | h0 => simp [nodeRepFun_zero]
    | hadd a b iha ihb =>
      rw [add_mul, nodeRepFun_add, nodeRepFun_add, iha, ihb, add_mul]
    | hsingle w₁ r₁ =>
      induction y using PathAlgebra.induction_linear with
      | h0 => simp [nodeRepFun_zero]
      | hadd a b iha ihb =>
        rw [mul_add, nodeRepFun_add, nodeRepFun_add, iha, ihb, mul_add]
      | hsingle w₂ r₂ =>
        rw [PathAlgebra.single_mul_single, nodeRepFun_single, nodeRepFun_single]
        unfold PathAlgebra.mulTerm
        by_cases h : w₁.1.2 = w₂.1.1
        · simp only [h, dite_true, nodeRepFun_single]
          rw [smul_mul_smul_comm, G.nodeMatrixUnit_mul]
          simp
        · simp only [h, dite_false, nodeRepFun_zero]
          rw [smul_mul_smul_comm, G.nodeMatrixUnit_mul]
          simp [h]

@[simp]
theorem nodeRep_single (w : G.TotalWalk) (c : ℂ) :
    G.nodeRep (PathAlgebra.single w c) = c • G.nodeMatrixUnit w.1.1 w.1.2 :=
  nodeRepFun_single G w c

@[simp]
theorem nodeRep_nodeIdem (u : G.Node) :
    G.nodeRep (PathAlgebra.nodeIdem ℂ G u) = G.nodeProj u := by
  simp [PathAlgebra.nodeIdem, PathAlgebra.walkBasis, nodeProj]

@[simp]
theorem nodeRep_channelGen (e : G.Channel) :
    G.nodeRep (PathAlgebra.channelGen ℂ G e) = G.channelOp e := by
  simp [PathAlgebra.channelGen, channelOp, totalWalkOfChannel]

/-- Unitary intertwining of `nodeRep` under any multigraph isomorphism `φ : G₁ ≅ G₂`. -/
theorem Iso.conjOpEquiv_nodeRep {G₁ G₂ : DirectedMultigraph.{u}} (φ : Iso G₁ G₂)
    (x : PathAlgebra ℂ G₁) :
    φ.conjOpEquiv (G₁.nodeRep x) = G₂.nodeRep (PathAlgebra.equivOfIso φ x) := by
  induction x using PathAlgebra.induction_linear with
  | h0 => simp
  | hadd a b iha ihb => simp [iha, ihb]
  | hsingle w c =>
    rw [nodeRep_single, PathAlgebra.equivOfIso_single, nodeRep_single, map_smul,
      φ.conjOpEquiv_nodeMatrixUnit]
    rfl

end PathAlgebraRepresentation

section LocalChannelAlgebra

variable (G : DirectedMultigraph.{u})

/-- The local channel `⋆`-subalgebra `𝒜_loc(G) = ℂ⟨1, {T_e, T_e† | e ∈ E}⟩` inside
`B(ℓ²(G.Node))`. -/
noncomputable def LocalChannelAlgebra : StarSubalgebra ℂ (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
  StarAlgebra.adjoin ℂ (Set.range G.channelOp)

/-- The local channel `C⋆`-subalgebra `𝒞*_loc(G) = cl(𝒜_loc(G)) ⊆ B(ℓ²(G.Node))`. -/
noncomputable def LocalChannelCStar : StarSubalgebra ℂ (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
  G.LocalChannelAlgebra.topologicalClosure

instance instIsClosedLocalChannelCStar :
    IsClosed (G.LocalChannelCStar : Set (G.NodeHilbert →L[ℂ] G.NodeHilbert)) :=
  G.LocalChannelAlgebra.isClosed_topologicalClosure

noncomputable instance instCStarAlgebraLocalChannelCStar :
    CStarAlgebra G.LocalChannelCStar :=
  StarSubalgebra.cstarAlgebra G.LocalChannelCStar

noncomputable instance instPartialOrderLocalChannelCStar :
    PartialOrder G.LocalChannelCStar :=
  CStarAlgebra.spectralOrder _

noncomputable instance instStarOrderedRingLocalChannelCStar :
    StarOrderedRing G.LocalChannelCStar :=
  CStarAlgebra.spectralOrderedRing _

/-- Channel generator `T_e` viewed as an element of `LocalChannelAlgebra G`. -/
noncomputable def channelElem (e : G.Channel) : G.LocalChannelAlgebra :=
  ⟨G.channelOp e, StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self e)⟩

/-- Channel generator `T_e` viewed as an element of `LocalChannelCStar G`. -/
noncomputable def channelCStarElem (e : G.Channel) : G.LocalChannelCStar :=
  ⟨G.channelOp e, G.LocalChannelAlgebra.le_topologicalClosure
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self e))⟩

/-- Inclusion `LocalChannelAlgebra G →⋆ₐ[ℂ] LocalChannelCStar G`. -/
noncomputable def localChannelToCStar : G.LocalChannelAlgebra →⋆ₐ[ℂ] G.LocalChannelCStar :=
  StarSubalgebra.inclusion G.LocalChannelAlgebra.le_topologicalClosure

theorem nodeProj_src_mem_localChannelAlgebra (e : G.Channel) :
    G.nodeProj (G.src e) ∈ G.LocalChannelAlgebra := by
  rw [← G.channelOp_mul_star_channelOp e]
  exact mul_mem (G.channelElem e).2 (star_mem (G.channelElem e).2)

theorem nodeProj_tgt_mem_localChannelAlgebra (e : G.Channel) :
    G.nodeProj (G.tgt e) ∈ G.LocalChannelAlgebra := by
  rw [← G.star_channelOp_mul_channelOp e]
  exact mul_mem (star_mem (G.channelElem e).2) (G.channelElem e).2

/-- Weakly connected relation on `G.Node`: equivalence closure of undirected adjacency. -/
def WeaklyConnected (u v : G.Node) : Prop :=
  Relation.EqvGen (fun a b ↦ G.Adj a b ∨ G.Adj b a) u v

theorem weaklyConnected_refl (u : G.Node) : G.WeaklyConnected u u :=
  Relation.EqvGen.refl u

theorem weaklyConnected_symm {u v : G.Node} (h : G.WeaklyConnected u v) :
    G.WeaklyConnected v u :=
  Relation.EqvGen.symm _ _ h

theorem weaklyConnected_trans {u v w : G.Node}
    (h1 : G.WeaklyConnected u v) (h2 : G.WeaklyConnected v w) :
    G.WeaklyConnected u w :=
  Relation.EqvGen.trans _ _ _ h1 h2

/-- The weakly connected component of a node `u : G.Node`. -/
def weakComponent (u : G.Node) : Set G.Node :=
  { v | G.WeaklyConnected u v }

/-- Every node in a non-trivial weakly connected component (containing at least two distinct nodes)
is incident to at least one channel, so its node projection `P_v` belongs to
`LocalChannelAlgebra G`. -/
theorem nodeProj_mem_localChannelAlgebra_of_weaklyConnected_ne {u v : G.Node}
    (hconn : G.WeaklyConnected u v) (hne : u ≠ v) :
    G.nodeProj u ∈ G.LocalChannelAlgebra ∧ G.nodeProj v ∈ G.LocalChannelAlgebra := by
  induction hconn with
  | rel a b hab =>
    rcases hab with h | h
    · obtain ⟨e⟩ := h
      refine ⟨?_, ?_⟩
      · rw [← e.2.1]; exact G.nodeProj_src_mem_localChannelAlgebra e.1
      · rw [← e.2.2]; exact G.nodeProj_tgt_mem_localChannelAlgebra e.1
    · obtain ⟨e⟩ := h
      refine ⟨?_, ?_⟩
      · rw [← e.2.2]; exact G.nodeProj_tgt_mem_localChannelAlgebra e.1
      · rw [← e.2.1]; exact G.nodeProj_src_mem_localChannelAlgebra e.1
  | refl a => exact (hne rfl).elim
  | symm a b _ ih =>
    have h := ih hne.symm
    exact ⟨h.2, h.1⟩
  | trans a b c h1 h2 ih1 ih2 =>
    by_cases hab : a = b
    · subst hab
      exact ih2 hne
    · by_cases hbc : b = c
      · subst hbc
        exact ih1 hne
      · exact ⟨(ih1 hab).1, (ih2 hbc).2⟩

/-- Canonical `⋆`-isomorphism `LocalChannelAlgebra G₁ ≃⋆ₐ[ℂ] LocalChannelAlgebra G₂` induced by any
multigraph isomorphism `φ : G₁ ≅ G₂`. -/
noncomputable def Iso.localChannelAlgebraEquiv {G₁ G₂ : DirectedMultigraph.{u}}
    (φ : Iso G₁ G₂) :
    G₁.LocalChannelAlgebra ≃⋆ₐ[ℂ] G₂.LocalChannelAlgebra := by
  have hmap : ∀ x ∈ G₁.LocalChannelAlgebra, φ.conjOpEquiv x ∈ G₂.LocalChannelAlgebra := by
    intro x hx
    have hsub : G₁.LocalChannelAlgebra ≤
        G₂.LocalChannelAlgebra.comap φ.conjOpEquiv.toStarAlgHom := by
      rw [LocalChannelAlgebra, StarAlgebra.adjoin_le_iff]
      rintro _ ⟨e, rfl⟩
      change φ.conjOpEquiv (G₁.channelOp e) ∈ G₂.LocalChannelAlgebra
      rw [φ.conjOpEquiv_channelOp]
      exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self _)
    exact hsub hx
  have hinv : ∀ y ∈ G₂.LocalChannelAlgebra, φ.conjOpEquiv.symm y ∈ G₁.LocalChannelAlgebra := by
    intro y hy
    have hsub : G₂.LocalChannelAlgebra ≤
        G₁.LocalChannelAlgebra.comap φ.conjOpEquiv.symm.toStarAlgHom := by
      rw [LocalChannelAlgebra, StarAlgebra.adjoin_le_iff]
      rintro _ ⟨e, rfl⟩
      change φ.conjOpEquiv.symm (G₂.channelOp e) ∈ G₁.LocalChannelAlgebra
      have heq : φ.conjOpEquiv.symm (G₂.channelOp e) = G₁.channelOp (φ.channelEquiv.symm e) := by
        apply φ.conjOpEquiv.injective
        change φ.conjOpEquiv (φ.conjOpEquiv.symm (G₂.channelOp e)) =
          φ.conjOpEquiv (G₁.channelOp (φ.channelEquiv.symm e))
        rw [StarAlgEquiv.apply_symm_apply, φ.conjOpEquiv_channelOp, Equiv.apply_symm_apply]
      rw [heq]
      exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self _)
    exact hsub hy
  exact
    { toFun := fun x ↦ ⟨φ.conjOpEquiv x.1, hmap x.1 x.2⟩
      invFun := fun y ↦ ⟨φ.conjOpEquiv.symm y.1, hinv y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (φ.conjOpEquiv.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (φ.conjOpEquiv.right_inv y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ.conjOpEquiv x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add φ.conjOpEquiv x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul φ.conjOpEquiv c x.1)
      map_star' := fun x ↦ Subtype.ext (map_star φ.conjOpEquiv x.1) }

/-- Canonical `C⋆`-algebra isomorphism `LocalChannelCStar G₁ ≃⋆ₐ[ℂ] LocalChannelCStar G₂` induced by
any multigraph isomorphism `φ : G₁ ≅ G₂`. -/
noncomputable def Iso.localChannelCStarEquiv {G₁ G₂ : DirectedMultigraph.{u}}
    (φ : Iso G₁ G₂) :
    G₁.LocalChannelCStar ≃⋆ₐ[ℂ] G₂.LocalChannelCStar := by
  have hcont : Continuous φ.conjOpEquiv := φ.conjOpEquiv_isometry.continuous
  have hcont_symm : Continuous φ.conjOpEquiv.symm := by
    have hiso : Isometry φ.conjOpEquiv.symm := fun x y ↦ by
      rw [← φ.conjOpEquiv_isometry (φ.conjOpEquiv.symm x) (φ.conjOpEquiv.symm y),
        StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
    exact hiso.continuous
  have hmap : ∀ x ∈ G₁.LocalChannelCStar, φ.conjOpEquiv x ∈ G₂.LocalChannelCStar := by
    intro x hx
    have hpre : (G₁.LocalChannelAlgebra : Set _) ⊆
        (φ.conjOpEquiv) ⁻¹' (G₂.LocalChannelCStar : Set _) := by
      intro a ha
      exact G₂.LocalChannelAlgebra.le_topologicalClosure (φ.localChannelAlgebraEquiv ⟨a, ha⟩).2
    have hcl : closure (G₁.LocalChannelAlgebra : Set _) ⊆
        (φ.conjOpEquiv) ⁻¹' (G₂.LocalChannelCStar : Set _) :=
      closure_minimal hpre (G₂.LocalChannelAlgebra.isClosed_topologicalClosure.preimage hcont)
    exact hcl hx
  have hinv : ∀ y ∈ G₂.LocalChannelCStar, φ.conjOpEquiv.symm y ∈ G₁.LocalChannelCStar := by
    intro y hy
    have hpre : (G₂.LocalChannelAlgebra : Set _) ⊆
        (φ.conjOpEquiv.symm) ⁻¹' (G₁.LocalChannelCStar : Set _) := by
      intro b hb
      exact G₁.LocalChannelAlgebra.le_topologicalClosure
        (φ.localChannelAlgebraEquiv.symm ⟨b, hb⟩).2
    have hcl : closure (G₂.LocalChannelAlgebra : Set _) ⊆
        (φ.conjOpEquiv.symm) ⁻¹' (G₁.LocalChannelCStar : Set _) :=
      closure_minimal hpre
        (G₁.LocalChannelAlgebra.isClosed_topologicalClosure.preimage hcont_symm)
    exact hcl hy
  exact
    { toFun := fun x ↦ ⟨φ.conjOpEquiv x.1, hmap x.1 x.2⟩
      invFun := fun y ↦ ⟨φ.conjOpEquiv.symm y.1, hinv y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (φ.conjOpEquiv.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (φ.conjOpEquiv.right_inv y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ.conjOpEquiv x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add φ.conjOpEquiv x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul φ.conjOpEquiv c x.1)
      map_star' := fun x ↦ Subtype.ext (map_star φ.conjOpEquiv x.1) }

@[simp]
theorem Iso.localChannelCStarEquiv_channelCStarElem {G₁ G₂ : DirectedMultigraph.{u}}
    (φ : Iso G₁ G₂) (e : G₁.Channel) :
    φ.localChannelCStarEquiv (G₁.channelCStarElem e) = G₂.channelCStarElem (φ.channelEquiv e) :=
  Subtype.ext (φ.conjOpEquiv_channelOp e)

end LocalChannelAlgebra

end DirectedMultigraph

namespace AcyclicMultigraph

section InfiniteChannelAlgebraTheorems

variable (G : AcyclicMultigraph.{u})

/-- By Axiom 5 (acyclicity), every single channel operator is square-zero: `T_e * T_e = 0`. -/
@[simp]
theorem channelOp_mul_self (e : G.Channel) : G.channelOp e * G.channelOp e = 0 :=
  G.nodeMatrixUnit_mul_of_ne (Ne.symm (G.acyclic.src_ne_tgt e))

/-- By Axiom 5 (acyclicity), every single channel operator is non-normal:
`T_e† * T_e ≠ T_e * T_e†`. -/
theorem star_channelOp_mul_ne_mul_star (e : G.Channel) :
    star (G.channelOp e) * G.channelOp e ≠ G.channelOp e * star (G.channelOp e) := by
  rw [DirectedMultigraph.star_channelOp_mul_channelOp,
    DirectedMultigraph.channelOp_mul_star_channelOp]
  exact G.nodeProj_ne_nodeProj (Ne.symm (G.acyclic.src_ne_tgt e))

/-- By acyclicity (`src e ≠ tgt e`), `T_e = (T_e * T_e†) * T_e - T_e * (T_e * T_e†)` holds
identically in `LocalChannelAlgebra G`. -/
theorem channelOp_eq_commutator (e : G.Channel) :
    G.channelOp e =
      (G.channelOp e * star (G.channelOp e)) * G.channelOp e -
        G.channelOp e * (G.channelOp e * star (G.channelOp e)) := by
  rw [DirectedMultigraph.channelOp_mul_star_channelOp]
  have h1 : G.nodeProj (G.src e) * G.channelOp e = G.channelOp e :=
    G.nodeMatrixUnit_mul_match (G.src e) (G.src e) (G.tgt e)
  have h2 : G.channelOp e * G.nodeProj (G.src e) = 0 :=
    G.nodeMatrixUnit_mul_of_ne (Ne.symm (G.acyclic.src_ne_tgt e))
  rw [h1, h2, sub_zero]

/-- Same explicit commutator identity inside `LocalChannelAlgebra G`. -/
theorem channelElem_eq_commutator (e : G.Channel) :
    G.channelElem e =
      (G.channelElem e * star (G.channelElem e)) * G.channelElem e -
        G.channelElem e * (G.channelElem e * star (G.channelElem e)) :=
  Subtype.ext (G.channelOp_eq_commutator e)

/-- Same explicit commutator identity inside `LocalChannelCStar G`. -/
theorem channelCStarElem_eq_commutator (e : G.Channel) :
    G.channelCStarElem e =
      (G.channelCStarElem e * star (G.channelCStarElem e)) * G.channelCStarElem e -
        G.channelCStarElem e * (G.channelCStarElem e * star (G.channelCStarElem e)) :=
  Subtype.ext (G.channelOp_eq_commutator e)

/-- Every positive-length element `x ∈ posWalkIdeal ℂ G` maps to a nilpotent bounded operator on
`NodeHilbert G`. -/
theorem isNilpotent_nodeRep_of_mem_posWalkIdeal
    {x : PathAlgebra ℂ G.toDirectedMultigraph}
    (hx : x ∈ PathAlgebra.posWalkIdeal ℂ G.toDirectedMultigraph) :
    IsNilpotent (G.nodeRep x) := by
  refine ⟨(PathAlgebra.walkSupportNodes x).card + 1, ?_⟩
  have hpow : ∀ k : ℕ, G.nodeRep (PathAlgebra.posPow x k) = (G.nodeRep x) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [PathAlgebra.posPow_succ, map_mul, ih, ← pow_succ]
  rw [← hpow, PathAlgebra.posPow_eq_zero_of_mem_posWalkIdeal G hx, map_zero]

/-- Unconditional operator resolvent inversion on `NodeHilbert G`: for every `x ∈ posWalkIdeal ℂ G`
in an arbitrary infinite acyclic multigraph, `1 - nodeRep x` is invertible in `B(ℓ²(G.Node))` with
exact inverse `1 + nodeRep (retardedQuasiInv x)`. -/
theorem one_sub_nodeRep_mul_one_add_nodeRep_retardedQuasiInv
    {x : PathAlgebra ℂ G.toDirectedMultigraph}
    (hx : x ∈ PathAlgebra.posWalkIdeal ℂ G.toDirectedMultigraph) :
    (1 - G.nodeRep x) * (1 + G.nodeRep (PathAlgebra.retardedQuasiInv x)) = 1 ∧
    (1 + G.nodeRep (PathAlgebra.retardedQuasiInv x)) * (1 - G.nodeRep x) = 1 := by
  have hL := congrArg G.nodeRep (PathAlgebra.retardedQuasiInv_sub_mul G hx)
  have hR := congrArg G.nodeRep (PathAlgebra.retardedQuasiInv_sub_mul_right G hx)
  rw [map_sub, map_mul] at hL hR
  constructor
  · calc
      (1 - G.nodeRep x) * (1 + G.nodeRep (PathAlgebra.retardedQuasiInv x))
        = 1 + (G.nodeRep (PathAlgebra.retardedQuasiInv x) -
            G.nodeRep x * G.nodeRep (PathAlgebra.retardedQuasiInv x)) - G.nodeRep x := by
          simp only [mul_add, sub_mul, one_mul, mul_one]
          abel
      _ = 1 := by rw [hL, add_sub_cancel_right]
  · calc
      (1 + G.nodeRep (PathAlgebra.retardedQuasiInv x)) * (1 - G.nodeRep x)
        = 1 + (G.nodeRep (PathAlgebra.retardedQuasiInv x) -
            G.nodeRep (PathAlgebra.retardedQuasiInv x) * G.nodeRep x) - G.nodeRep x := by
          simp only [add_mul, mul_sub, one_mul, mul_one]
          abel
      _ = 1 := by rw [hR, add_sub_cancel_right]

/-- `LocalChannelAlgebra G` is commutative if and only if `G` has no channels
(`IsEmpty G.Channel`). -/
theorem isMulCommutative_localChannelAlgebra_iff :
    Std.Commutative (α := G.LocalChannelAlgebra) (· * ·) ↔ IsEmpty G.Channel := by
  constructor
  · intro hcomm
    refine ⟨fun e ↦ ?_⟩
    have heq := congrArg Subtype.val (hcomm.comm (star (G.channelElem e)) (G.channelElem e))
    exact G.star_channelOp_mul_ne_mul_star e heq
  · intro hEmpty
    have hrange : Set.range G.channelOp = ∅ := Set.range_eq_empty_iff.mpr hEmpty
    have hbot : G.LocalChannelAlgebra = ⊥ :=
      le_antisymm
        (by rw [DirectedMultigraph.LocalChannelAlgebra, hrange, StarAlgebra.adjoin_le_iff]; simp)
        bot_le
    refine ⟨fun x y ↦ ?_⟩
    have hx : x.1 ∈ (⊥ : StarSubalgebra ℂ (G.NodeHilbert →L[ℂ] G.NodeHilbert)) := hbot ▸ x.2
    have hy : y.1 ∈ (⊥ : StarSubalgebra ℂ (G.NodeHilbert →L[ℂ] G.NodeHilbert)) := hbot ▸ y.2
    rcases Algebra.mem_bot.mp hx with ⟨a, ha⟩
    rcases Algebra.mem_bot.mp hy with ⟨b, hb⟩
    apply Subtype.ext
    change x.1 * y.1 = y.1 * x.1
    rw [← ha, ← hb, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a b]

/-- `LocalChannelCStar G` is commutative if and only if `IsEmpty G.Channel`. -/
theorem isMulCommutative_localChannelCStar_iff :
    Std.Commutative (α := G.LocalChannelCStar) (· * ·) ↔ IsEmpty G.Channel := by
  constructor
  · intro hcomm
    refine ⟨fun e ↦ ?_⟩
    have heq := congrArg Subtype.val
      (hcomm.comm (star (G.channelCStarElem e)) (G.channelCStarElem e))
    exact G.star_channelOp_mul_ne_mul_star e heq
  · intro hEmpty
    have hrange : Set.range G.channelOp = ∅ := Set.range_eq_empty_iff.mpr hEmpty
    have hbot : G.LocalChannelAlgebra = ⊥ :=
      le_antisymm
        (by rw [DirectedMultigraph.LocalChannelAlgebra, hrange, StarAlgebra.adjoin_le_iff]; simp)
        bot_le
    have hbotC : G.LocalChannelCStar = ⊥ := by
      rw [DirectedMultigraph.LocalChannelCStar, hbot]
      apply SetLike.coe_injective
      let B : StarSubalgebra ℂ (G.NodeHilbert →L[ℂ] G.NodeHilbert) := ⊥
      let Bset : Set (G.NodeHilbert →L[ℂ] G.NodeHilbert) := B
      change closure Bset = Bset
      have hclosed : IsClosed Bset := by
        have heq : Bset =
            (Submodule.span ℂ {(1 : G.NodeHilbert →L[ℂ] G.NodeHilbert)} : Set _) := by
          ext T
          simp only [Bset, B, SetLike.mem_coe, StarSubalgebra.mem_bot,
            Submodule.mem_span_singleton]
          rfl
        rw [heq]
        exact Submodule.isClosed_of_finiteDimensional _
      exact hclosed.closure_eq
    refine ⟨fun x y ↦ ?_⟩
    have hx : x.1 ∈ (⊥ : StarSubalgebra ℂ (G.NodeHilbert →L[ℂ] G.NodeHilbert)) := hbotC ▸ x.2
    have hy : y.1 ∈ (⊥ : StarSubalgebra ℂ (G.NodeHilbert →L[ℂ] G.NodeHilbert)) := hbotC ▸ y.2
    rcases Algebra.mem_bot.mp hx with ⟨a, ha⟩
    rcases Algebra.mem_bot.mp hy with ⟨b, hb⟩
    apply Subtype.ext
    change x.1 * y.1 = y.1 * x.1
    rw [← ha, ← hb, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a b]

/-- Every unital `ℂ`-algebra homomorphism (in particular every `⋆`-character)
`χ : LocalChannelAlgebra G →ₐ[ℂ] ℂ` vanishes on every single channel generator `T_e`. -/
theorem character_channelElem_eq_zero (χ : G.LocalChannelAlgebra →ₐ[ℂ] ℂ) (e : G.Channel) :
    χ (G.channelElem e) = 0 := by
  have hsq : G.channelElem e * G.channelElem e = 0 := Subtype.ext (G.channelOp_mul_self e)
  have h0 : χ (G.channelElem e) * χ (G.channelElem e) = 0 := by
    rw [← map_mul, hsq, map_zero]
  exact mul_self_eq_zero.mp h0

/-- Same universal character blindness on `LocalChannelCStar G`. -/
theorem character_channelCStarElem_eq_zero (χ : G.LocalChannelCStar →ₐ[ℂ] ℂ) (e : G.Channel) :
    χ (G.channelCStarElem e) = 0 := by
  have hsq : G.channelCStarElem e * G.channelCStarElem e = 0 :=
    Subtype.ext (G.channelOp_mul_self e)
  have h0 : χ (G.channelCStarElem e) * χ (G.channelCStarElem e) = 0 := by
    rw [← map_mul, hsq, map_zero]
  exact mul_self_eq_zero.mp h0

/-- Any tracial linear functional `τ` on `LocalChannelAlgebra G` vanishes on every channel operator
`T_e` (via the explicit commutator identity `T_e = [T_e T_e†, T_e]`). -/
theorem tracial_channelElem_eq_zero (τ : G.LocalChannelAlgebra →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (e : G.Channel) :
    τ (G.channelElem e) = 0 := by
  rw [G.channelElem_eq_commutator e, map_sub, htr, sub_self]

/-- Any tracial linear functional `τ` on `LocalChannelCStar G` vanishes on every channel operator
`T_e`. -/
theorem tracial_channelCStarElem_eq_zero (τ : G.LocalChannelCStar →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (e : G.Channel) :
    τ (G.channelCStarElem e) = 0 := by
  rw [G.channelCStarElem_eq_commutator e, map_sub, htr, sub_self]

/-- Any tracial linear functional assigns equal value to the source and target projections of every
channel (`τ(P_{src e}) = τ(P_{tgt e})`). -/
theorem tracial_nodeProj_src_eq_tgt (τ : G.LocalChannelAlgebra →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (e : G.Channel) :
    τ ⟨G.nodeProj (G.src e), G.nodeProj_src_mem_localChannelAlgebra e⟩ =
      τ ⟨G.nodeProj (G.tgt e), G.nodeProj_tgt_mem_localChannelAlgebra e⟩ := by
  have h1 : (⟨G.nodeProj (G.src e), G.nodeProj_src_mem_localChannelAlgebra e⟩ :
      G.LocalChannelAlgebra) = G.channelElem e * star (G.channelElem e) :=
    Subtype.ext (G.channelOp_mul_star_channelOp e).symm
  have h2 : (⟨G.nodeProj (G.tgt e), G.nodeProj_tgt_mem_localChannelAlgebra e⟩ :
      G.LocalChannelAlgebra) = star (G.channelElem e) * G.channelElem e :=
    Subtype.ext (G.star_channelOp_mul_channelOp e).symm
  rw [h1, h2, htr]

/-- Any tracial linear functional `τ` on `LocalChannelAlgebra G` takes a constant value on all node
projections `P_u` within any weakly connected component. -/
theorem tracial_nodeProj_eq_of_weaklyConnected (τ : G.LocalChannelAlgebra →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) {u v : G.Node}
    (hconn : G.WeaklyConnected u v)
    (hu : G.nodeProj u ∈ G.LocalChannelAlgebra)
    (hv : G.nodeProj v ∈ G.LocalChannelAlgebra) :
    τ ⟨G.nodeProj u, hu⟩ = τ ⟨G.nodeProj v, hv⟩ := by
  induction hconn with
  | refl a => rfl
  | rel a b hab =>
    rcases hab with h | h
    · obtain ⟨⟨c, rfl, rfl⟩⟩ := h
      exact G.tracial_nodeProj_src_eq_tgt τ htr c
    · obtain ⟨⟨c, rfl, rfl⟩⟩ := h
      exact (G.tracial_nodeProj_src_eq_tgt τ htr c).symm
  | symm a b _ ih =>
    exact (ih hv hu).symm
  | trans a b c h1 h2 ih1 ih2 =>
    by_cases hab : a = b
    · subst hab
      exact ih2 hu hv
    · have hb : G.nodeProj b ∈ G.LocalChannelAlgebra :=
        (G.nodeProj_mem_localChannelAlgebra_of_weaklyConnected_ne h1 hab).2
      exact (ih1 hu hb).trans (ih2 hb hv)

/-- Any positive linear functional `τ` (`0 ≤ τ(a† a)`) on a `⋆`-subalgebra of `B(NodeHilbert G)`
with a finite set `S` of equal-weight node projections inside the algebra satisfies
`|S| * (τ(P_u)).re ≤ (τ(1)).re`. -/
theorem card_mul_re_le_of_equal_nodeProj {A : StarSubalgebra ℂ (G.NodeHilbert →L[ℂ] G.NodeHilbert)}
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ a : A, 0 ≤ (τ (star a * a)).re)
    (S : Finset G.Node)
    (hmem : ∀ v ∈ S, G.nodeProj v ∈ A)
    {c : ℝ} (hc : ∀ (v : G.Node) (hv : v ∈ S), (τ ⟨G.nodeProj v, hmem v hv⟩).re = c) :
    (S.card : ℝ) * c ≤ (τ 1).re := by
  let P : A := ∑ v ∈ S.attach, ⟨G.nodeProj v.1, hmem v.1 v.2⟩
  have hPval : P.1 = ∑ v ∈ S, G.nodeProj v := by
    rw [show P.1 = ∑ v ∈ S.attach, (⟨G.nodeProj v.1, hmem v.1 v.2⟩ : A).1 from
      map_sum (A.subtype.toAddMonoidHom) _ _]
    exact Finset.sum_attach S (fun v ↦ G.nodeProj v)
  have hQ : (1 - P) = star (1 - P) * (1 - P) := by
    apply Subtype.ext
    change (1 - P.1) = star (1 - P.1) * (1 - P.1)
    rw [hPval]
    exact G.one_sub_sum_nodeProj_eq_star_mul_self S
  have hnonneg : 0 ≤ (τ (1 - P)).re := by
    rw [hQ]
    exact hpos (1 - P)
  have hsum : (τ P).re = (S.card : ℝ) * c := by
    rw [map_sum, Complex.re_sum]
    calc
      ∑ v ∈ S.attach, (τ ⟨G.nodeProj v.1, hmem v.1 v.2⟩).re
        = ∑ _v ∈ S.attach, c := Finset.sum_congr rfl fun v _ ↦ hc v.1 v.2
      _ = (S.attach.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ) * c := by rw [Finset.card_attach]
  rw [map_sub, Complex.sub_re, hsum] at hnonneg
  linarith

/-- In any acyclic multigraph `G`, if a node `u` belongs to an infinite weakly connected component,
then every positive tracial linear functional `τ` on `LocalChannelAlgebra G` vanishes on the node
projection `P_u` (`τ(P_u) = 0`). -/
theorem tracial_nodeProj_eq_zero_of_infinite_weakComponent
    (τ : G.LocalChannelAlgebra →ₗ[ℂ] ℂ)
    (hpos : ∀ a : G.LocalChannelAlgebra, 0 ≤ τ (star a * a))
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    {u : G.Node} (hinf : (G.weakComponent u).Infinite)
    (hu : G.nodeProj u ∈ G.LocalChannelAlgebra) :
    τ ⟨G.nodeProj u, hu⟩ = 0 := by
  have hself : (⟨G.nodeProj u, hu⟩ : G.LocalChannelAlgebra) =
      star ⟨G.nodeProj u, hu⟩ * ⟨G.nodeProj u, hu⟩ := by
    apply Subtype.ext
    change G.nodeProj u = star (G.nodeProj u) * G.nodeProj u
    rw [G.star_nodeProj, G.nodeProj_mul_self]
  have hnonnegC : (0 : ℂ) ≤ τ ⟨G.nodeProj u, hu⟩ := by
    rw [hself]
    exact hpos ⟨G.nodeProj u, hu⟩
  have hre_nonneg : 0 ≤ (τ ⟨G.nodeProj u, hu⟩).re := (Complex.le_def.mp hnonnegC).1
  have him_zero : (τ ⟨G.nodeProj u, hu⟩).im = 0 := (Complex.le_def.mp hnonnegC).2.symm
  have hpos_re : ∀ a : G.LocalChannelAlgebra, 0 ≤ (τ (star a * a)).re :=
    fun a ↦ (Complex.le_def.mp (hpos a)).1
  have hre_zero : (τ ⟨G.nodeProj u, hu⟩).re = 0 := by
    by_contra hne
    have hre_pos : 0 < (τ ⟨G.nodeProj u, hu⟩).re := lt_of_le_of_ne hre_nonneg (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt ((τ 1).re / (τ ⟨G.nodeProj u, hu⟩).re)
    obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq n
    have hmem : ∀ v ∈ S, G.nodeProj v ∈ G.LocalChannelAlgebra := by
      intro v hv
      have hconn : G.WeaklyConnected u v := hSsub hv
      by_cases huv : u = v
      · subst huv; exact hu
      · exact (G.nodeProj_mem_localChannelAlgebra_of_weaklyConnected_ne hconn huv).2
    have hconst : ∀ (v : G.Node) (hv : v ∈ S),
        (τ ⟨G.nodeProj v, hmem v hv⟩).re = (τ ⟨G.nodeProj u, hu⟩).re := by
      intro v hv
      exact congrArg Complex.re
        (G.tracial_nodeProj_eq_of_weaklyConnected τ htr (hSsub hv) hu (hmem v hv)).symm
    have hbound := G.card_mul_re_le_of_equal_nodeProj τ hpos_re S hmem hconst
    rw [hScard] at hbound
    have hlt : (τ 1).re < (n : ℝ) * (τ ⟨G.nodeProj u, hu⟩).re := (div_lt_iff₀ hre_pos).mp hn
    linarith
  exact Complex.ext hre_zero him_zero

/-- Whenever a channel `e` lies in an infinite weakly connected component (such as every channel in
`intChain` or `infiniteStarGraph`), every positive tracial functional `τ` on
`LocalChannelAlgebra G` satisfies `τ(T_e† * T_e) = 0` even though `T_e ≠ 0`. In particular, no
faithful tracial state can exist on `LocalChannelAlgebra G` (or `LocalChannelCStar G`). -/
theorem no_faithful_tracial_state_of_infinite_weakComponent
    (τ : G.LocalChannelAlgebra →ₗ[ℂ] ℂ)
    (hpos : ∀ a : G.LocalChannelAlgebra, 0 ≤ τ (star a * a))
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    {e : G.Channel} (hinf : (G.weakComponent (G.tgt e)).Infinite) :
    τ (star (G.channelElem e) * G.channelElem e) = 0 ∧ G.channelElem e ≠ 0 := by
  constructor
  · have hEq : star (G.channelElem e) * G.channelElem e =
        ⟨G.nodeProj (G.tgt e), G.nodeProj_tgt_mem_localChannelAlgebra e⟩ :=
      Subtype.ext (G.star_channelOp_mul_channelOp e)
    rw [hEq]
    exact G.tracial_nodeProj_eq_zero_of_infinite_weakComponent τ hpos htr hinf _
  · intro h0
    have h1 := congrArg (fun x : G.LocalChannelAlgebra ↦ ‖x.1‖) h0
    simp [DirectedMultigraph.channelElem] at h1

/-- Corollary on the `C⋆`-algebra `LocalChannelCStar G`: no faithful tracial positive linear map
(`CStarAlgebra.PositiveLinearMap`) exists whenever any channel lies in an infinite weakly
connected component. -/
theorem no_faithful_tracial_posMap_cstar_of_infinite_weakComponent
    (τ : G.LocalChannelCStar →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    {e : G.Channel} (hinf : (G.weakComponent (G.tgt e)).Infinite) :
    τ (star (G.channelCStarElem e) * G.channelCStarElem e) = 0 ∧
      G.channelCStarElem e ≠ 0 := by
  let τ₀ : G.LocalChannelAlgebra →ₗ[ℂ] ℂ :=
    τ.toLinearMap.comp G.localChannelToCStar.toLinearMap
  have hpos₀ : ∀ a : G.LocalChannelAlgebra, 0 ≤ τ₀ (star a * a) := by
    intro a
    change 0 ≤ τ (G.localChannelToCStar (star a * a))
    rw [map_mul, map_star]
    exact τ.map_nonneg (star_mul_self_nonneg _)
  have htr₀ : ∀ a b : G.LocalChannelAlgebra, τ₀ (a * b) = τ₀ (b * a) := by
    intro a b
    change τ (G.localChannelToCStar (a * b)) = τ (G.localChannelToCStar (b * a))
    rw [map_mul G.localChannelToCStar, map_mul G.localChannelToCStar, htr]
  have h := G.no_faithful_tracial_state_of_infinite_weakComponent τ₀ hpos₀ htr₀ hinf
  refine ⟨?_, ?_⟩
  · have hEq : G.localChannelToCStar (star (G.channelElem e) * G.channelElem e) =
        star (G.channelCStarElem e) * G.channelCStarElem e := rfl
    rw [← hEq]
    exact h.1
  · intro h0
    apply h.2
    exact Subtype.ext (congrArg (fun x : G.LocalChannelCStar ↦ x.1) h0)

/-- Every two nodes of `intChainGraph` are weakly connected, so every weak component is all of `ℤ`
(hence infinite). -/
theorem intChainGraphGraph_weakComponent_infinite (u : intChainGraph.Node) :
    (intChainGraph.weakComponent u).Infinite := by
  let u₀ : ℤ := u
  let ofInt : ℤ → intChainGraph.Node := id
  have huniv : intChainGraph.weakComponent u = Set.univ := by
    ext v
    simp only [DirectedMultigraph.weakComponent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hstep : ∀ k : ℕ,
        intChainGraph.WeaklyConnected u (ofInt (u₀ + (k : ℤ))) ∧
        intChainGraph.WeaklyConnected u (ofInt (u₀ - (k : ℤ))) := by
      intro k
      induction k with
      | zero =>
        have h1 : ofInt (u₀ + (0 : ℕ)) = u := by change u₀ + 0 = u₀; omega
        have h2 : ofInt (u₀ - (0 : ℕ)) = u := by change u₀ - 0 = u₀; omega
        rw [h1, h2]
        exact ⟨intChainGraph.weaklyConnected_refl u, intChainGraph.weaklyConnected_refl u⟩
      | succ k ih =>
        constructor
        · refine intChainGraph.weaklyConnected_trans ih.1 (Relation.EqvGen.rel _ _ (Or.inl ?_))
          exact ⟨⟨u₀ + (k : ℤ), rfl,
            by change u₀ + (k : ℤ) + 1 = u₀ + ((k + 1 : ℕ) : ℤ); omega⟩⟩
        · refine intChainGraph.weaklyConnected_trans ih.2 (Relation.EqvGen.rel _ _ (Or.inr ?_))
          exact ⟨⟨u₀ - ((k + 1 : ℕ) : ℤ), rfl,
            by change u₀ - ((k + 1 : ℕ) : ℤ) + 1 = u₀ - (k : ℤ); omega⟩⟩
    let v₀ : ℤ := v
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (v₀ - u₀)
    · have hv : v = ofInt (u₀ + (k : ℤ)) := by change v₀ = u₀ + k; omega
      exact hv ▸ (hstep k).1
    · have hv : v = ofInt (u₀ - (k : ℤ)) := by change v₀ = u₀ - k; omega
      exact hv ▸ (hstep k).2
  rw [huniv]
  have : Infinite intChainGraph.Node := inferInstanceAs (Infinite ℤ)
  exact Set.infinite_univ

/-- Every two nodes of `infiniteStarGraph` are weakly connected, so every weak component is
infinite. -/
theorem infiniteStarGraph_weakComponent_infinite (u : infiniteStarGraph.Node) :
    (infiniteStarGraph.weakComponent u).Infinite := by
  have hnone : ∀ w : infiniteStarGraph.Node, infiniteStarGraph.WeaklyConnected none w := by
    intro w
    cases w with
    | none => exact infiniteStarGraph.weaklyConnected_refl none
    | some n =>
      exact Relation.EqvGen.rel _ _ (Or.inl ⟨⟨n, rfl, rfl⟩⟩)
  have huniv : infiniteStarGraph.weakComponent u = Set.univ := by
    ext v
    simp only [DirectedMultigraph.weakComponent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact infiniteStarGraph.weaklyConnected_trans
      (infiniteStarGraph.weaklyConnected_symm (hnone u)) (hnone v)
  rw [huniv]
  have : Infinite infiniteStarGraph.Node := inferInstanceAs (Infinite (Option ℕ))
  exact Set.infinite_univ

/-- On `infiniteStarGraph`, the partial channel sum `S_N = ∑_{n < N} T_{e_n}` satisfies
`√N ≤ ‖S_N‖` for every `N : ℕ`, proving that no single bounded global adjacency operator can
exist without a bounded-degree hypothesis. -/
theorem infiniteStarGraph_partial_sum_norm_ge_sqrt (N : ℕ) :
    Real.sqrt N ≤ ‖∑ n ∈ Finset.range N, infiniteStarGraph.channelOp n‖ := by
  by_cases hN : N = 0
  · subst hN
    simp
  · let uNone : infiniteStarGraph.Node := none
    let uSome : ℕ → infiniteStarGraph.Node := fun n ↦ some n
    let ch : ℕ → infiniteStarGraph.Channel := id
    let S : infiniteStarGraph.NodeHilbert →L[ℂ] infiniteStarGraph.NodeHilbert :=
      ∑ n ∈ Finset.range N, infiniteStarGraph.channelOp (ch n)
    let ψ : infiniteStarGraph.NodeHilbert :=
      ∑ n ∈ Finset.range N, infiniteStarGraph.nodeKet (uSome n)
    have hSψ : S ψ = (N : ℂ) • infiniteStarGraph.nodeKet uNone := by
      have hsumApply : ∀ (M : ℕ) (x : infiniteStarGraph.NodeHilbert),
          (∑ n ∈ Finset.range M, infiniteStarGraph.channelOp (ch n)) x =
            ∑ n ∈ Finset.range M, infiniteStarGraph.channelOp (ch n) x := by
        intro M x
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, add_apply, ih]
      rw [show S ψ = ∑ n ∈ Finset.range N, infiniteStarGraph.channelOp (ch n) ψ from
        hsumApply N ψ]
      have hterm : ∀ n ∈ Finset.range N,
          infiniteStarGraph.channelOp (ch n) ψ = infiniteStarGraph.nodeKet uNone := by
        intro n hn
        change infiniteStarGraph.nodeMatrixUnit uNone (uSome n) ψ = _
        rw [DirectedMultigraph.nodeMatrixUnit_apply]
        have hψn : ψ (uSome n) = 1 := by
          change (∑ m ∈ Finset.range N, infiniteStarGraph.nodeKet (uSome m)) (uSome n) = 1
          rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single n]
          · simp [DirectedMultigraph.nodeKet_apply]
          · intro m _ hmn
            have hne : uSome n ≠ uSome m := by
              intro h; exact hmn (Option.some.inj h).symm
            simp [DirectedMultigraph.nodeKet_apply, hne]
          · intro hnot
            exact (hnot hn).elim
        rw [hψn, one_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    have hnormSψ : ‖S ψ‖ = (N : ℝ) := by
      rw [hSψ, norm_smul, DirectedMultigraph.norm_nodeKet, mul_one, Complex.norm_natCast]
    have hnormψ_sq : ‖ψ‖ ^ 2 = (N : ℝ) := by
      have hinner : ⟪ψ, ψ⟫_ℂ = (‖ψ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K ψ
      rw [← Complex.ofReal_inj, Complex.ofReal_pow, ← hinner]
      simp only [ψ, sum_inner, inner_sum]
      calc
        ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
            ⟪infiniteStarGraph.nodeKet (uSome i), infiniteStarGraph.nodeKet (uSome j)⟫_ℂ
          = ∑ j ∈ Finset.range N, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.sum_eq_single j]
            · exact infiniteStarGraph.inner_nodeKet_self (uSome j)
            · intro i _ hij
              have hne : uSome i ≠ uSome j := fun h ↦ hij (Option.some.inj h)
              exact infiniteStarGraph.inner_nodeKet_of_ne hne
            · intro hnot
              exact (hnot hj).elim
        _ = (N : ℂ) := by simp
    have hnormψ : ‖ψ‖ = Real.sqrt N := by
      rw [← Real.sqrt_sq (norm_nonneg ψ), hnormψ_sq]
    have hle : (N : ℝ) ≤ ‖S‖ * Real.sqrt N := by
      calc
        (N : ℝ) = ‖S ψ‖ := hnormSψ.symm
        _ ≤ ‖S‖ * ‖ψ‖ := S.le_opNorm ψ
        _ = ‖S‖ * Real.sqrt N := by rw [hnormψ]
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
    have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
    change Real.sqrt N ≤ ‖S‖
    nlinarith

end InfiniteChannelAlgebraTheorems

end AcyclicMultigraph

namespace DirectedMultigraph

/-- If finite partial sums `∑_{e ∈ F} w e • T_e` are uniformly bounded in operator norm by `M`,
then for any finite set `F` of outgoing channels from a common source `u` with pairwise distinct
targets and constant weight `c`, `‖c‖ * √|F| ≤ M`. -/
theorem norm_weight_mul_sqrt_card_le_of_uniform_bound (G : DirectedMultigraph.{u})
    {w : G.Channel → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ F : Finset G.Channel, ‖∑ e ∈ F, w e • G.channelOp e‖ ≤ M)
    {u : G.Node} {c : ℂ} (F : Finset G.Channel)
    (hsrc : ∀ e ∈ F, G.src e = u)
    (htgt_inj : ∀ e₁ ∈ F, ∀ e₂ ∈ F, G.tgt e₁ = G.tgt e₂ → e₁ = e₂)
    (hw : ∀ e ∈ F, w e = c) :
    ‖c‖ * Real.sqrt (F.card : ℝ) ≤ M := by
  classical
  let ψ : G.NodeHilbert := ∑ e ∈ F, G.nodeKet (G.tgt e)
  have hψ_apply : ∀ e ∈ F, ψ (G.tgt e) = 1 := by
    intro e he
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single e]
    · simp [nodeKet_apply]
    · intro e' he' hne
      have hne_tgt : G.tgt e ≠ G.tgt e' := fun h ↦ hne (htgt_inj e' he' e he h.symm)
      simp [nodeKet_apply, hne_tgt]
    · intro hnot; exact (hnot he).elim
  have hnorm_ψ_sq : ‖ψ‖ ^ 2 = (F.card : ℝ) := by
    have hinner : ⟪ψ, ψ⟫_ℂ = (‖ψ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K ψ
    rw [← Complex.ofReal_inj, Complex.ofReal_pow, ← hinner]
    simp only [ψ, sum_inner, inner_sum]
    have hdiag : ∀ e ∈ F, ∑ e' ∈ F, ⟪G.nodeKet (G.tgt e'), G.nodeKet (G.tgt e)⟫_ℂ = 1 := by
      intro e he
      rw [Finset.sum_eq_single e]
      · exact G.inner_nodeKet_self _
      · intro e' he' hne
        exact G.inner_nodeKet_of_ne (fun h ↦ hne (htgt_inj e' he' e he h))
      · intro hnot; exact (hnot he).elim
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.ofReal_natCast]
  have hnorm_ψ : ‖ψ‖ = Real.sqrt (F.card : ℝ) := by
    rw [← hnorm_ψ_sq, Real.sqrt_sq (norm_nonneg ψ)]
  have hact : (∑ e ∈ F, w e • G.channelOp e) ψ = ((F.card : ℂ) * c) • G.nodeKet u := by
    rw [sum_apply]
    have hterm : ∀ e ∈ F, (w e • G.channelOp e) ψ = c • G.nodeKet u := by
      intro e he
      rw [smul_apply, channelOp, nodeMatrixUnit_apply, hψ_apply e he, one_smul, hw e he, hsrc e he]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hle : (F.card : ℝ) * ‖c‖ ≤ M * Real.sqrt (F.card : ℝ) := by
    have hop := (∑ e ∈ F, w e • G.channelOp e).le_opNorm ψ
    rw [hact, norm_smul, norm_mul, Complex.norm_natCast, G.norm_nodeKet, mul_one, hnorm_ψ] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right (hbound F) (Real.sqrt_nonneg _))
  by_cases h0 : F.card = 0
  · simp [h0, hM]
  · have hpos : (0 : ℝ) < Real.sqrt (F.card : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))
    have hsq : (F.card : ℝ) = Real.sqrt (F.card : ℝ) * Real.sqrt (F.card : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    have hmul : (‖c‖ * Real.sqrt (F.card : ℝ)) * Real.sqrt (F.card : ℝ) ≤
        M * Real.sqrt (F.card : ℝ) := by
      calc
        (‖c‖ * Real.sqrt (F.card : ℝ)) * Real.sqrt (F.card : ℝ)
          = (Real.sqrt (F.card : ℝ) * Real.sqrt (F.card : ℝ)) * ‖c‖ := by ring
        _ = (F.card : ℝ) * ‖c‖ := by rw [← hsq]
        _ ≤ M * Real.sqrt (F.card : ℝ) := hle
    exact le_of_mul_le_mul_right hmul hpos

end DirectedMultigraph

namespace AcyclicMultigraph

/-- On `infiniteStarGraph`, the zero weight is the only `Aut`-invariant channel weighting whose
finite partial sums are uniformly bounded in operator norm. -/
theorem eq_zero_of_autInvariant_uniform_bound_infiniteStarGraph
    {w : infiniteStarGraph.Channel → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hAut : ∀ (φ : Iso infiniteStarGraph infiniteStarGraph) (e : infiniteStarGraph.Channel),
      w (φ.channelEquiv e) = w e)
    (hbound : ∀ F : Finset infiniteStarGraph.Channel,
      ‖∑ e ∈ F, w e • infiniteStarGraph.channelOp e‖ ≤ M) :
    ∀ e : infiniteStarGraph.Channel, w e = 0 := by
  let e0 : infiniteStarGraph.Channel := (0 : ℕ)
  have hconst : ∀ e : infiniteStarGraph.Channel, w e = w e0 := by
    intro e
    let n : ℕ := e
    let φ : Iso infiniteStarGraph infiniteStarGraph :=
      { nodeEquiv := (Equiv.optionCongr (Equiv.swap (0 : ℕ) n) : Option ℕ ≃ Option ℕ)
        channelEquiv := (Equiv.swap (0 : ℕ) n : ℕ ≃ ℕ)
        src_comm := fun _ ↦ rfl
        tgt_comm := fun _ ↦ rfl }
    have h := hAut φ e0
    change w ((Equiv.swap (0 : ℕ) n) 0) = w e0 at h
    rw [Equiv.swap_apply_left] at h
    exact h
  have hw0 : w e0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖w e0‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (M / ‖w e0‖)
    let F : Finset infiniteStarGraph.Channel := (Finset.range (N * N) : Finset ℕ)
    have hle :=
      infiniteStarGraph.toDirectedMultigraph.norm_weight_mul_sqrt_card_le_of_uniform_bound
        hM hbound (u := (none : infiniteStarGraph.Node)) (c := w e0) F
        (fun _ _ ↦ rfl)
        (fun _ _ _ _ h ↦ Option.some.inj h)
        (fun e _ ↦ hconst e)
    have hcard : (F.card : ℝ) = (N : ℝ) * (N : ℝ) := by
      change ((Finset.range (N * N)).card : ℝ) = (N : ℝ) * (N : ℝ)
      simp
    rw [hcard, Real.sqrt_mul_self (Nat.cast_nonneg N)] at hle
    have hdiv : (N : ℝ) ≤ M / ‖w e0‖ := (le_div_iff₀' hpos).mpr hle
    linarith
  intro e
  rw [hconst e, hw0]

end AcyclicMultigraph
