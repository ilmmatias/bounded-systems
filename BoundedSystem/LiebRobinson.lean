module

public import BoundedSystem.Growth
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
This module derives an emergent continuous-time light cone and an explicit discrete Lieb–Robinson
bound for unitary Hamiltonian evolution `U_H(t) = exp((t * i) • H)` on `NodeHilbert G = ℓ²(G.Node)`
directly from Axiom 4 (channel locality):

* Undirected graph neighborhood thickening `thicken G R k` and regional separation predicate
  `DistAtLeast G R₁ R₂ d` (`∀ k < d, Disjoint (G.thicken R₁ k) R₂`).
* `IsOneLocal G H`: operator-algebraic 1-locality (`P_{(thickenOnce R)ᶜ} * H * P_R = 0` for all
  regions `R`), closed under linear combinations and adjoints (`IsOneLocal.star`), and satisfied by
  every node projection `P_u`, channel partial isometry `T_e`, bounded-degree global adjacency
  `globalAdj G h`, and canonical nearest-neighbor Hamiltonian `H = A + A†`.
* Exact algebraic support growth under iterated commutators `adOp H`: if `SupportedIn R X` and
  `IsOneLocal H`, then `(adOp H ^ k) X` is supported in `thicken G R k`, so
  `[(adOp H ^ k) X, Y] = 0` whenever `k < d` and `DistAtLeast G R₁ R₂ d`.
* Exact BCH / Hadamard identity `exp (adOp A) X = exp A * X * exp (-A)` proved via commuting left
  and right multiplication superoperators on `B(ℓ²(G.Node))`.
* Discrete Lieb–Robinson bound (`liebRobinson_bound`): for any 1-local bounded operator `H`, regions
  `R₁, R₂` at distance `≥ d`, and observables `X, Y` supported in `R₁, R₂`,
  `‖[U_H(-t) X U_H(t), Y]‖ ≤ 2 ‖X‖ ‖Y‖ · ((2 ‖H‖ |t|)^d / d!) · exp(2 ‖H‖ |t|)`.
* Bounded-degree specialization (`liebRobinson_bound_nearestNeighbor`) with explicit velocity
  `v_LR = 4 √(dOut · dIn)` for `H = globalAdj G h + (globalAdj G h)†`, and exact zero-leakage
  commutation for all `t : ℝ` when `R₁` is a closed subsystem
  (`commute_heisenberg_of_isClosedSubsystem`).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Finset
open NormedSpace

universe u

namespace DirectedMultigraph

section RegionThickening

variable (G : DirectedMultigraph.{u})

/-- Undirected 1-step adjacency relation on `G.Node` induced by directed channels. -/
def UndirAdj (u v : G.Node) : Prop :=
  (∃ e : G.Channel, G.src e = u ∧ G.tgt e = v) ∨
    (∃ e : G.Channel, G.src e = v ∧ G.tgt e = u)

theorem undirAdj_symm {u v : G.Node} (h : G.UndirAdj u v) : G.UndirAdj v u :=
  h.symm

/-- One-step undirected neighborhood thickening of a node region `R : Set G.Node`. -/
def thickenOnce (R : Set G.Node) : Set G.Node :=
  R ∪ { v : G.Node | ∃ u ∈ R, G.UndirAdj u v }

/-- `k`-step undirected neighborhood thickening of a node region `R : Set G.Node`. -/
def thicken (R : Set G.Node) : ℕ → Set G.Node
  | 0 => R
  | k + 1 => G.thickenOnce (thicken R k)

/-- Regions `R₁` and `R₂` have undirected graph distance at least `d` if every `k`-step thickening
of `R₁` with `k < d` remains disjoint from `R₂`. -/
def DistAtLeast (R₁ R₂ : Set G.Node) (d : ℕ) : Prop :=
  ∀ k < d, Disjoint (G.thicken R₁ k) R₂

theorem subset_thickenOnce (R : Set G.Node) : R ⊆ G.thickenOnce R :=
  Set.subset_union_left

theorem thickenOnce_mono {R₁ R₂ : Set G.Node} (h : R₁ ⊆ R₂) :
    G.thickenOnce R₁ ⊆ G.thickenOnce R₂ := by
  rintro v (hv | ⟨u, hu, hadj⟩)
  · exact Or.inl (h hv)
  · exact Or.inr ⟨u, h hu, hadj⟩

theorem thicken_mono {R₁ R₂ : Set G.Node} (h : R₁ ⊆ R₂) :
    ∀ k : ℕ, G.thicken R₁ k ⊆ G.thicken R₂ k
  | 0 => h
  | k + 1 => G.thickenOnce_mono (thicken_mono h k)

theorem subset_thickenOnce_compl_compl (R : Set G.Node) :
    R ⊆ (G.thickenOnce (G.thickenOnce R)ᶜ)ᶜ := by
  intro u hu hbad
  rcases hbad with hnot | ⟨w, hw, hadj⟩
  · exact hnot (G.subset_thickenOnce R hu)
  · exact hw (Or.inr ⟨u, hu, G.undirAdj_symm hadj⟩)

/-- A closed subsystem is invariant under neighborhood thickening. -/
theorem thickenOnce_eq_of_isClosedSubsystem {R : Set G.Node} (hR : G.IsClosedSubsystem R) :
    G.thickenOnce R = R := by
  apply Set.Subset.antisymm _ (G.subset_thickenOnce R)
  rintro v (hv | ⟨u, hu, ⟨e, hs, ht⟩ | ⟨e, hs, ht⟩⟩)
  · exact hv
  · exact ht ▸ (hR e).mp (hs.symm ▸ hu)
  · exact hs ▸ (hR e).mpr (ht.symm ▸ hu)

theorem thicken_eq_of_isClosedSubsystem {R : Set G.Node} (hR : G.IsClosedSubsystem R) :
    ∀ k : ℕ, G.thicken R k = R
  | 0 => rfl
  | k + 1 => by
    change G.thickenOnce (G.thicken R k) = R
    rw [thicken_eq_of_isClosedSubsystem hR k, G.thickenOnce_eq_of_isClosedSubsystem hR]

end RegionThickening

section OneLocalOperators

variable (G : DirectedMultigraph.{u})

theorem regionProj_mul_of_subset {R₁ R₂ : Set G.Node} (h : R₁ ⊆ R₂) :
    G.regionProj R₂ * G.regionProj R₁ = G.regionProj R₁ := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  ext u
  change G.regionProj R₂ (G.regionProj R₁ ψ) u = G.regionProj R₁ ψ u
  simp only [regionProj_apply]
  by_cases hu : u ∈ R₁
  · simp [hu, h hu]
  · simp [hu]

theorem regionProj_mul_of_subset_right {R₁ R₂ : Set G.Node} (h : R₁ ⊆ R₂) :
    G.regionProj R₁ * G.regionProj R₂ = G.regionProj R₁ := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  ext u
  change G.regionProj R₁ (G.regionProj R₂ ψ) u = G.regionProj R₁ ψ u
  simp only [regionProj_apply]
  by_cases hu : u ∈ R₁
  · simp [hu, h hu]
  · simp [hu]

theorem regionProj_mul_of_disjoint {R₁ R₂ : Set G.Node} (h : Disjoint R₁ R₂) :
    G.regionProj R₁ * G.regionProj R₂ = 0 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  ext u
  change G.regionProj R₁ (G.regionProj R₂ ψ) u = 0
  simp only [regionProj_apply]
  by_cases hu : u ∈ R₁
  · have hu2 : u ∉ R₂ := Set.disjoint_left.mp h hu
    simp [hu, hu2]
  · simp [hu]

/-- An operator `X ∈ B(ℓ²(G.Node))` is strictly supported in region `R` if `P_R X = X = X P_R`. -/
def SupportedIn (R : Set G.Node) (X : G.NodeHilbert →L[ℂ] G.NodeHilbert) : Prop :=
  G.regionProj R * X = X ∧ X * G.regionProj R = X

theorem supportedIn_compress (R : Set G.Node) (X : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    G.SupportedIn R (G.compress R X) := by
  constructor
  · rw [compress, ← mul_assoc, ← mul_assoc, G.regionProj_mul_self]
  · rw [compress, mul_assoc, G.regionProj_mul_self]

theorem supportedIn_nodeProj {R : Set G.Node} {u : G.Node} (hu : u ∈ R) :
    G.SupportedIn R (G.nodeProj u) := by
  constructor
  · refine ContinuousLinearMap.ext fun ψ ↦ ?_
    change G.regionProj R (G.nodeProj u ψ) = G.nodeProj u ψ
    rw [nodeProj, nodeMatrixUnit_apply, map_smul, G.regionProj_nodeKet]
    simp [hu]
  · refine ContinuousLinearMap.ext fun ψ ↦ ?_
    change G.nodeProj u (G.regionProj R ψ) = G.nodeProj u ψ
    rw [nodeProj, nodeMatrixUnit_apply, nodeMatrixUnit_apply, regionProj_apply]
    simp [hu]

theorem supportedIn_channelOp {R : Set G.Node} {e : G.Channel}
    (hsrc : G.src e ∈ R) (htgt : G.tgt e ∈ R) :
    G.SupportedIn R (G.channelOp e) := by
  constructor
  · rw [G.regionProj_mul_channelOp]; simp [hsrc]
  · rw [G.channelOp_mul_regionProj]; simp [htgt]

theorem mul_eq_zero_of_supportedIn_disjoint {R₁ R₂ : Set G.Node} (hdisj : Disjoint R₁ R₂)
    {X Y : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hX : G.SupportedIn R₁ X) (hY : G.SupportedIn R₂ Y) :
    X * Y = 0 := by
  calc
    X * Y = (X * G.regionProj R₁) * (G.regionProj R₂ * Y) := by rw [hX.2, hY.1]
    _ = X * (G.regionProj R₁ * G.regionProj R₂) * Y := by simp [mul_assoc]
    _ = 0 := by rw [G.regionProj_mul_of_disjoint hdisj, mul_zero, zero_mul]

/-- An operator `H ∈ B(ℓ²(G.Node))` is 1-local (Axiom 4 local interaction) if it maps every region
`R` into its 1-step neighborhood `thickenOnce R`: `P_{(thickenOnce R)ᶜ} * H * P_R = 0`. -/
def IsOneLocal (H : G.NodeHilbert →L[ℂ] G.NodeHilbert) : Prop :=
  ∀ R : Set G.Node, G.regionProj (G.thickenOnce R)ᶜ * H * G.regionProj R = 0

theorem isOneLocal_iff_mul_regionProj (H : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    G.IsOneLocal H ↔
      ∀ R : Set G.Node,
        G.regionProj (G.thickenOnce R) * H * G.regionProj R = H * G.regionProj R := by
  constructor
  · intro hH R
    have h0 := hH R
    rw [G.regionProj_compl, sub_mul, one_mul, sub_mul, sub_eq_zero] at h0
    exact h0.symm
  · intro hH R
    rw [G.regionProj_compl, sub_mul, one_mul, sub_mul, sub_eq_zero]
    exact (hH R).symm

theorem isOneLocal_zero : G.IsOneLocal 0 := by
  intro R; simp

theorem isOneLocal_add {H₁ H₂ : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (h₁ : G.IsOneLocal H₁) (h₂ : G.IsOneLocal H₂) : G.IsOneLocal (H₁ + H₂) := by
  intro R
  rw [mul_add, add_mul, h₁ R, h₂ R, add_zero]

theorem isOneLocal_smul (c : ℂ) {H : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hH : G.IsOneLocal H) : G.IsOneLocal (c • H) := by
  intro R
  rw [mul_smul_comm, smul_mul_assoc, hH R, smul_zero]

theorem isOneLocal_neg {H : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hH : G.IsOneLocal H) : G.IsOneLocal (-H) := by
  intro R
  rw [mul_neg, neg_mul, hH R, neg_zero]

/-- 1-locality is preserved under taking adjoints (by symmetry of `UndirAdj`). -/
theorem isOneLocal_star {H : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hH : G.IsOneLocal H) : G.IsOneLocal (star H) := by
  intro R
  have hsub := G.subset_thickenOnce_compl_compl R
  have hP := G.regionProj_mul_of_subset_right hsub
  have hzero : G.regionProj R * H * G.regionProj (G.thickenOnce R)ᶜ = 0 := by
    calc
      G.regionProj R * H * G.regionProj (G.thickenOnce R)ᶜ
        = (G.regionProj R * G.regionProj (G.thickenOnce (G.thickenOnce R)ᶜ)ᶜ) *
            H * G.regionProj (G.thickenOnce R)ᶜ := by rw [hP]
      _ = G.regionProj R *
            (G.regionProj (G.thickenOnce (G.thickenOnce R)ᶜ)ᶜ * H *
              G.regionProj (G.thickenOnce R)ᶜ) := by simp [mul_assoc]
      _ = 0 := by rw [hH (G.thickenOnce R)ᶜ, mul_zero]
  have hstar := congrArg star hzero
  simpa [star_mul, mul_assoc] using hstar

theorem isOneLocal_regionProj_mul_eq {H : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hH : G.IsOneLocal H) (R : Set G.Node) :
    G.regionProj R * H * G.regionProj (G.thickenOnce R) = G.regionProj R * H := by
  have hstar := (G.isOneLocal_iff_mul_regionProj (star H)).mp (G.isOneLocal_star hH) R
  have h := congrArg star hstar
  simpa [star_mul, mul_assoc] using h

/-- Every bounded-degree global adjacency operator `globalAdj G h` is 1-local. -/
theorem isOneLocal_globalAdj {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    G.IsOneLocal (G.globalAdj h) := by
  intro R
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  ext v
  change G.regionProj (G.thickenOnce R)ᶜ (G.globalAdj h (G.regionProj R ψ)) v = 0
  rw [regionProj_apply]
  by_cases hv : v ∈ (G.thickenOnce R)ᶜ
  · simp only [hv, ↓reduceIte, globalAdj_apply]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hsrc : G.src e = v := (h.mem_outEdges v e).mp he
    have htgt : G.tgt e ∉ R := fun ht ↦
      hv (Or.inr ⟨G.tgt e, ht, Or.inr ⟨e, hsrc, rfl⟩⟩)
    rw [regionProj_apply]
    simp only [htgt, ↓reduceIte]
  · simp only [hv, ↓reduceIte]

/-- The canonical bounded-degree nearest-neighbor Hamiltonian `H = A + A†` is self-adjoint and
1-local. -/
theorem isOneLocal_nearestNeighborHamiltonian {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    G.IsOneLocal (G.globalAdj h + star (G.globalAdj h)) :=
  G.isOneLocal_add (G.isOneLocal_globalAdj h) (G.isOneLocal_star (G.isOneLocal_globalAdj h))

theorem isSelfAdjoint_nearestNeighborHamiltonian {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    IsSelfAdjoint (G.globalAdj h + star (G.globalAdj h)) := by
  change star (G.globalAdj h + star (G.globalAdj h)) = G.globalAdj h + star (G.globalAdj h)
  rw [star_add, star_star, add_comm]

theorem norm_nearestNeighborHamiltonian_le {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn) :
    ‖G.globalAdj h + star (G.globalAdj h)‖ ≤ 2 * Real.sqrt ((dOut : ℝ) * (dIn : ℝ)) := by
  have h1 := G.norm_globalAdj_le h
  have h2 : ‖star (G.globalAdj h)‖ ≤ Real.sqrt ((dOut : ℝ) * (dIn : ℝ)) := by
    rwa [norm_star]
  calc
    ‖G.globalAdj h + star (G.globalAdj h)‖
      ≤ ‖G.globalAdj h‖ + ‖star (G.globalAdj h)‖ := norm_add_le _ _
    _ ≤ Real.sqrt ((dOut : ℝ) * (dIn : ℝ)) + Real.sqrt ((dOut : ℝ) * (dIn : ℝ)) := add_le_add h1 h2
    _ = 2 * Real.sqrt ((dOut : ℝ) * (dIn : ℝ)) := by ring

end OneLocalOperators

section AdjointSuperoperators

variable (G : DirectedMultigraph.{u})

noncomputable local instance instAlgebraRatEndOp :
    Algebra ℚ
      ((G.NodeHilbert →L[ℂ] G.NodeHilbert) →L[ℂ] (G.NodeHilbert →L[ℂ] G.NodeHilbert)) :=
  Algebra.ofModule (fun r x y ↦ smul_mul_assoc r x y) (fun r x y ↦ mul_smul_comm r x y)

noncomputable local instance instNormedAlgebraRatEndOp :
    NormedAlgebra ℚ
      ((G.NodeHilbert →L[ℂ] G.NodeHilbert) →L[ℂ] (G.NodeHilbert →L[ℂ] G.NodeHilbert)) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem hasSum_exp_complex {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • x ^ n) (NormedSpace.exp x) := by
  have hsum := (NormedSpace.expSeries ℂ 𝔸).hasSum (x := x)
    (by simp [NormedSpace.expSeries_radius_eq_top])
  rw [NormedSpace.expSeries_sum_eq] at hsum
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simpa only [NormedSpace.expSeries_apply_eq] using hsum

/-- Left multiplication superoperator `X ↦ A * X` on `B(ℓ²(G.Node))`. -/
noncomputable def mulLeftOp (A : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    (G.NodeHilbert →L[ℂ] G.NodeHilbert) →L[ℂ] (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X
      map_add' := fun X Y ↦ mul_add A X Y
      map_smul' := fun c X ↦ mul_smul_comm c A X }
    ‖A‖
    (fun X ↦ norm_mul_le A X)

/-- Right multiplication superoperator `X ↦ X * A` on `B(ℓ²(G.Node))`. -/
noncomputable def mulRightOp (A : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    (G.NodeHilbert →L[ℂ] G.NodeHilbert) →L[ℂ] (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X * A
      map_add' := fun X Y ↦ add_mul X Y A
      map_smul' := fun c X ↦ smul_mul_assoc c X A }
    ‖A‖
    (fun X ↦ by rw [mul_comm]; exact norm_mul_le X A)

/-- Commutator superoperator `adOp A : X ↦ A * X - X * A` on `B(ℓ²(G.Node))`. -/
noncomputable def adOp (A : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    (G.NodeHilbert →L[ℂ] G.NodeHilbert) →L[ℂ] (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
  G.mulLeftOp A - G.mulRightOp A

@[simp]
theorem mulLeftOp_apply (A X : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    G.mulLeftOp A X = A * X := rfl

@[simp]
theorem mulRightOp_apply (A X : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    G.mulRightOp A X = X * A := rfl

@[simp]
theorem adOp_apply (A X : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    G.adOp A X = A * X - X * A := rfl

theorem norm_mulLeftOp_le (A : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    ‖G.mulLeftOp A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

theorem norm_mulRightOp_le (A : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    ‖G.mulRightOp A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

theorem norm_adOp_le (A : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    ‖G.adOp A‖ ≤ 2 * ‖A‖ := by
  calc
    ‖G.adOp A‖ = ‖G.mulLeftOp A - G.mulRightOp A‖ := rfl
    _ ≤ ‖G.mulLeftOp A‖ + ‖G.mulRightOp A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ + ‖A‖ := add_le_add (G.norm_mulLeftOp_le A) (G.norm_mulRightOp_le A)
    _ = 2 * ‖A‖ := by ring

theorem commute_mulLeftOp_mulRightOp (A B : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    Commute (G.mulLeftOp A) (G.mulRightOp B) := by
  refine ContinuousLinearMap.ext fun X ↦ ?_
  change A * (X * B) = (A * X) * B
  rw [mul_assoc]

theorem mulLeftOp_pow_apply (A X : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    ∀ n : ℕ, (G.mulLeftOp A ^ n) X = A ^ n * X
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mulLeftOp_apply,
      mulLeftOp_pow_apply A X n, mul_assoc]

theorem neg_mulRightOp_pow_apply (A X : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    ∀ n : ℕ, ((-G.mulRightOp A) ^ n) X = X * (-A) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', pow_succ, mul_apply_eq_comp, neg_apply,
      mulRightOp_apply, neg_mulRightOp_pow_apply A X n, mul_neg, mul_neg, mul_assoc]

theorem exp_mulLeftOp_apply (A X : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    NormedSpace.exp (G.mulLeftOp A) X = NormedSpace.exp A * X := by
  have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (G.mulLeftOp A ^ n)) X)
      (NormedSpace.exp (G.mulLeftOp A) X) :=
    (hasSum_exp_complex (G.mulLeftOp A)).map
      (ContinuousLinearMap.apply ℂ _ X) (ContinuousLinearMap.apply ℂ _ X).continuous
  have h2 : HasSum (fun n : ℕ ↦ G.mulRightOp X ((n.factorial : ℂ)⁻¹ • A ^ n))
      (G.mulRightOp X (NormedSpace.exp A)) :=
    (hasSum_exp_complex A).map
      (G.mulRightOp X) (G.mulRightOp X).continuous
  have heq : (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (G.mulLeftOp A ^ n)) X) =
      (fun n : ℕ ↦ G.mulRightOp X ((n.factorial : ℂ)⁻¹ • A ^ n)) := by
    funext n
    simp only [smul_apply, G.mulLeftOp_pow_apply, mulRightOp_apply, smul_mul_assoc]
  rw [heq] at h1
  exact h1.unique h2

theorem exp_neg_mulRightOp_apply (A X : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    NormedSpace.exp (-G.mulRightOp A) X = X * NormedSpace.exp (-A) := by
  have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • ((-G.mulRightOp A) ^ n)) X)
      (NormedSpace.exp (-G.mulRightOp A) X) :=
    (hasSum_exp_complex (-G.mulRightOp A)).map
      (ContinuousLinearMap.apply ℂ _ X) (ContinuousLinearMap.apply ℂ _ X).continuous
  have h2 : HasSum (fun n : ℕ ↦ G.mulLeftOp X ((n.factorial : ℂ)⁻¹ • (-A) ^ n))
      (G.mulLeftOp X (NormedSpace.exp (-A))) :=
    (hasSum_exp_complex (-A)).map
      (G.mulLeftOp X) (G.mulLeftOp X).continuous
  have heq : (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • ((-G.mulRightOp A) ^ n)) X) =
      (fun n : ℕ ↦ G.mulLeftOp X ((n.factorial : ℂ)⁻¹ • (-A) ^ n)) := by
    funext n
    simp only [smul_apply, G.neg_mulRightOp_pow_apply, mulLeftOp_apply, mul_smul_comm]
  rw [heq] at h1
  exact h1.unique h2

/-- Exact Hadamard / BCH identity on `B(ℓ²(G.Node))`:
`exp(adOp A)(X) = exp(A) * X * exp(-A)`. -/
theorem exp_adOp_apply (A X : G.NodeHilbert →L[ℂ] G.NodeHilbert) :
    NormedSpace.exp (G.adOp A) X = NormedSpace.exp A * X * NormedSpace.exp (-A) := by
  have hcomm : Commute (G.mulLeftOp A) (-G.mulRightOp A) :=
    (G.commute_mulLeftOp_mulRightOp A A).neg_right
  have hsub : G.adOp A = G.mulLeftOp A + (-G.mulRightOp A) := sub_eq_add_neg _ _
  rw [hsub, NormedSpace.exp_add_of_commute hcomm, mul_apply_eq_comp,
    G.exp_neg_mulRightOp_apply, G.exp_mulLeftOp_apply, mul_assoc]

/-- Support growth under a single commutator with a 1-local operator: if `X` is supported in `R`,
then `adOp A X` is supported in `thickenOnce R`. -/
theorem supportedIn_adOp_of_isOneLocal {R : Set G.Node}
    {A X : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hA : G.IsOneLocal A) (hX : G.SupportedIn R X) :
    G.SupportedIn (G.thickenOnce R) (G.adOp A X) := by
  have hsub := G.subset_thickenOnce R
  have hPL := G.regionProj_mul_of_subset hsub
  have hPR := G.regionProj_mul_of_subset_right hsub
  have hleft_A : G.regionProj (G.thickenOnce R) * A * G.regionProj R = A * G.regionProj R :=
    (G.isOneLocal_iff_mul_regionProj A).mp hA R
  have hright_A : G.regionProj R * A * G.regionProj (G.thickenOnce R) = G.regionProj R * A :=
    G.isOneLocal_regionProj_mul_eq hA R
  constructor
  · rw [adOp_apply, mul_sub]
    congr 1
    · calc
        G.regionProj (G.thickenOnce R) * (A * X)
          = G.regionProj (G.thickenOnce R) * (A * (G.regionProj R * X)) := by rw [hX.1]
        _ = (G.regionProj (G.thickenOnce R) * A * G.regionProj R) * X := by simp [mul_assoc]
        _ = A * G.regionProj R * X := by rw [hleft_A]
        _ = A * X := by rw [mul_assoc, hX.1]
    · calc
        G.regionProj (G.thickenOnce R) * (X * A)
          = G.regionProj (G.thickenOnce R) * ((G.regionProj R * X) * A) := by rw [hX.1]
        _ = (G.regionProj (G.thickenOnce R) * G.regionProj R) * X * A := by simp [mul_assoc]
        _ = G.regionProj R * X * A := by rw [hPL]
        _ = X * A := by rw [hX.1]
  · rw [adOp_apply, sub_mul]
    congr 1
    · calc
        (A * X) * G.regionProj (G.thickenOnce R)
          = (A * (X * G.regionProj R)) * G.regionProj (G.thickenOnce R) := by rw [hX.2]
        _ = A * X * (G.regionProj R * G.regionProj (G.thickenOnce R)) := by simp [mul_assoc]
        _ = A * X * G.regionProj R := by rw [hPR]
        _ = A * X := by rw [mul_assoc, hX.2]
    · calc
        (X * A) * G.regionProj (G.thickenOnce R)
          = ((X * G.regionProj R) * A) * G.regionProj (G.thickenOnce R) := by rw [hX.2]
        _ = X * (G.regionProj R * A * G.regionProj (G.thickenOnce R)) := by simp [mul_assoc]
        _ = X * (G.regionProj R * A) := by rw [hright_A]
        _ = X * A := by rw [← mul_assoc, hX.2]

/-- Iterated support growth: `(adOp A ^ k) X` is supported in `thicken G R k`. -/
theorem supportedIn_adOp_pow_of_isOneLocal {R : Set G.Node}
    {A X : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hA : G.IsOneLocal A) (hX : G.SupportedIn R X) :
    ∀ k : ℕ, G.SupportedIn (G.thicken R k) ((G.adOp A ^ k) X)
  | 0 => by simpa [thicken] using hX
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp]
    exact G.supportedIn_adOp_of_isOneLocal hA
      (supportedIn_adOp_pow_of_isOneLocal hA hX k)

end AdjointSuperoperators

section LiebRobinsonBound

variable (G : DirectedMultigraph.{u})


private theorem factorial_mul_factorial_le_factorial_add (d m : ℕ) :
    d.factorial * m.factorial ≤ (m + d).factorial := by
  have hchoose : 1 ≤ Nat.choose (m + d) d :=
    Nat.choose_pos (Nat.le_add_left d m)
  have hid := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d m)
  rw [Nat.add_sub_cancel] at hid
  calc
    d.factorial * m.factorial
      = 1 * (d.factorial * m.factorial) := (one_mul _).symm
    _ ≤ Nat.choose (m + d) d * (d.factorial * m.factorial) :=
        Nat.mul_le_mul_right _ hchoose
    _ = Nat.choose (m + d) d * d.factorial * m.factorial := by ring
    _ = (m + d).factorial := hid

/-- Discrete Lieb–Robinson bound for continuous-time unitary evolution `U_H(t) = exp((t * i) • H)`
generated by any 1-local bounded operator `H`: for regions `R₁, R₂` at undirected graph distance
`≥ d` and observables `X, Y` supported in `R₁, R₂`,
`‖[U_H(-t) X U_H(t), Y]‖ ≤ 2 ‖X‖ ‖Y‖ · ((2 ‖H‖ |t|)^d / d!) · exp(2 ‖H‖ |t|)`. -/
theorem liebRobinson_bound {R₁ R₂ : Set G.Node} {d : ℕ}
    (hdist : G.DistAtLeast R₁ R₂ d)
    {H X Y : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hH : G.IsOneLocal H) (hX : G.SupportedIn R₁ X) (hY : G.SupportedIn R₂ Y) (t : ℝ) :
    let U : ℝ → (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
      fun s ↦ NormedSpace.exp (((s : ℂ) * Complex.I) • H)
    ‖(U (-t) * X * U t) * Y - Y * (U (-t) * X * U t)‖ ≤
      2 * ‖X‖ * ‖Y‖ * ((2 * ‖H‖ * |t|) ^ d / (d.factorial : ℝ)) * Real.exp (2 * ‖H‖ * |t|) := by
  intro U
  let A : G.NodeHilbert →L[ℂ] G.NodeHilbert := ((-(t : ℂ)) * Complex.I) • H
  have hA_loc : G.IsOneLocal A := G.isOneLocal_smul _ hH
  have hU_neg : U (-t) = NormedSpace.exp A := by
    simp only [U, A, Complex.ofReal_neg]
  have hU_pos : U t = NormedSpace.exp (-A) := by
    have hneg : -A = ((t : ℂ) * Complex.I) • H := by
      simp [A]
    rw [hneg]
  have hHeis : U (-t) * X * U t = NormedSpace.exp (G.adOp A) X := by
    rw [hU_neg, hU_pos, G.exp_adOp_apply]
  have hcomm_norm :
      ‖(U (-t) * X * U t) * Y - Y * (U (-t) * X * U t)‖ =
        ‖G.adOp Y (NormedSpace.exp (G.adOp A) X)‖ := by
    rw [hHeis, adOp_apply, norm_sub_rev]
  rw [hcomm_norm]
  let f : ℕ → (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
    fun n ↦ G.adOp Y (((n.factorial : ℂ)⁻¹ • (G.adOp A ^ n)) X)
  have hsum_ad : HasSum f (G.adOp Y (NormedSpace.exp (G.adOp A) X)) := by
    have h0 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (G.adOp A ^ n)) X)
        (NormedSpace.exp (G.adOp A) X) :=
      (hasSum_exp_complex (G.adOp A)).map
        (ContinuousLinearMap.apply ℂ _ X) (ContinuousLinearMap.apply ℂ _ X).continuous
    exact h0.map (G.adOp Y) (G.adOp Y).continuous
  have hf_zero : ∀ n < d, f n = 0 := by
    intro n hn
    have hsupp : G.SupportedIn (G.thicken R₁ n) ((G.adOp A ^ n) X) :=
      G.supportedIn_adOp_pow_of_isOneLocal hA_loc hX n
    have hdisj : Disjoint (G.thicken R₁ n) R₂ := hdist n hn
    have h1 : Y * (G.adOp A ^ n) X = 0 :=
      G.mul_eq_zero_of_supportedIn_disjoint hdisj.symm hY hsupp
    have h2 : (G.adOp A ^ n) X * Y = 0 :=
      G.mul_eq_zero_of_supportedIn_disjoint hdisj hsupp hY
    simp only [f, smul_apply, map_smul, adOp_apply, h1, h2, sub_self, smul_zero]
  have hsum_shift : HasSum (fun m : ℕ ↦ f (m + d)) (G.adOp Y (NormedSpace.exp (G.adOp A) X)) := by
    have hrange : ∑ n ∈ Finset.range d, f n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ hf_zero n (Finset.mem_range.mp hn)
    have h := (hasSum_nat_add_iff' d).mpr hsum_ad
    rwa [hrange, sub_zero] at h
  let r : ℝ := 2 * ‖H‖ * |t|
  have hnormA : 2 * ‖A‖ = r := by
    simp only [A, norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, r]
    ring
  let g : ℕ → ℝ := fun m ↦
    2 * ‖X‖ * ‖Y‖ * (r ^ d / (d.factorial : ℝ)) * ((m.factorial : ℝ)⁻¹ * r ^ m)
  have hterm_le : ∀ m : ℕ, ‖f (m + d)‖ ≤ g m := by
    intro m
    have hdm_le : (d.factorial : ℝ) * (m.factorial : ℝ) ≤ ((m + d).factorial : ℝ) := by
      exact_mod_cast factorial_mul_factorial_le_factorial_add d m
    have hinv_le : (((m + d).factorial : ℝ))⁻¹ ≤ (d.factorial : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hdm_le
    have hf_norm : ‖f (m + d)‖ ≤
        (((m + d).factorial : ℝ))⁻¹ * (2 * ‖Y‖ * (r ^ (m + d) * ‖X‖)) := by
      simp only [f, smul_apply, map_smul, norm_smul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        ‖G.adOp Y ((G.adOp A ^ (m + d)) X)‖
          ≤ ‖G.adOp Y‖ * ‖(G.adOp A ^ (m + d)) X‖ := (G.adOp Y).le_opNorm _
        _ ≤ (2 * ‖Y‖) * (‖G.adOp A ^ (m + d)‖ * ‖X‖) :=
            mul_le_mul (G.norm_adOp_le Y) ((G.adOp A ^ (m + d)).le_opNorm X)
              (norm_nonneg _) (by positivity)
        _ ≤ (2 * ‖Y‖) * (‖G.adOp A‖ ^ (m + d) * ‖X‖) := by
            have hpow_le : ‖G.adOp A ^ (m + d)‖ ≤ ‖G.adOp A‖ ^ (m + d) := by
              cases hmd : m + d with
              | zero =>
                simpa using ContinuousLinearMap.opNorm_le_bound
                  (1 : (G.NodeHilbert →L[ℂ] G.NodeHilbert) →L[ℂ]
                    (G.NodeHilbert →L[ℂ] G.NodeHilbert))
                  (by norm_num) (fun Z ↦ by simp)
              | succ k => exact norm_pow_le' (G.adOp A) (Nat.succ_pos k)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg X)) (by positivity)
        _ ≤ (2 * ‖Y‖) * (r ^ (m + d) * ‖X‖) := by
            have hpow : ‖G.adOp A‖ ^ (m + d) ≤ r ^ (m + d) :=
              pow_le_pow_left₀ (norm_nonneg _) (hnormA ▸ G.norm_adOp_le A) _
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (norm_nonneg X)) (by positivity)
    calc
      ‖f (m + d)‖
        ≤ (((m + d).factorial : ℝ))⁻¹ * (2 * ‖Y‖ * (r ^ (m + d) * ‖X‖)) := hf_norm
      _ ≤ ((d.factorial : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹) * (2 * ‖Y‖ * (r ^ (m + d) * ‖X‖)) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = g m := by
          simp only [g, pow_add, div_eq_mul_inv]
          ring
  have hsum_exp : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * r ^ m) (Real.exp r) := by
    have h := NormedSpace.expSeries_div_hasSum_exp r
    simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul] using h
  have hsum_g : HasSum g (2 * ‖X‖ * ‖Y‖ * (r ^ d / (d.factorial : ℝ)) * Real.exp r) :=
    hsum_exp.mul_left (2 * ‖X‖ * ‖Y‖ * (r ^ d / (d.factorial : ℝ)))
  have hsumm_f : Summable (fun m : ℕ ↦ ‖f (m + d)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_g.summable
  calc
    ‖G.adOp Y (NormedSpace.exp (G.adOp A) X)‖
      = ‖∑' m : ℕ, f (m + d)‖ := by rw [hsum_shift.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖f (m + d)‖ := norm_tsum_le_tsum_norm hsumm_f
    _ ≤ ∑' m : ℕ, g m := hsumm_f.tsum_le_tsum hterm_le hsum_g.summable
    _ = 2 * ‖X‖ * ‖Y‖ * (r ^ d / (d.factorial : ℝ)) * Real.exp r := hsum_g.tsum_eq

/-- Bounded-degree specialization for the canonical nearest-neighbor Hamiltonian
`H = globalAdj G h + (globalAdj G h)†`: explicit Lieb–Robinson velocity
`v_LR = 4 * √(dOut * dIn)`. -/
theorem liebRobinson_bound_nearestNeighbor {dOut dIn : ℕ} (h : G.BoundedDegree dOut dIn)
    {R₁ R₂ : Set G.Node} {d : ℕ} (hdist : G.DistAtLeast R₁ R₂ d)
    {X Y : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hX : G.SupportedIn R₁ X) (hY : G.SupportedIn R₂ Y) (t : ℝ) :
    let H : G.NodeHilbert →L[ℂ] G.NodeHilbert := G.globalAdj h + star (G.globalAdj h)
    let U : ℝ → (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
      fun s ↦ NormedSpace.exp (((s : ℂ) * Complex.I) • H)
    let v : ℝ := 4 * Real.sqrt ((dOut : ℝ) * (dIn : ℝ))
    ‖(U (-t) * X * U t) * Y - Y * (U (-t) * X * U t)‖ ≤
      2 * ‖X‖ * ‖Y‖ * ((v * |t|) ^ d / (d.factorial : ℝ)) * Real.exp (v * |t|) := by
  intro H U v
  have h1 := G.liebRobinson_bound hdist (G.isOneLocal_nearestNeighborHamiltonian h) hX hY t
  have hH_le : 2 * ‖H‖ * |t| ≤ v * |t| := by
    have hle := G.norm_nearestNeighborHamiltonian_le h
    have hv : v = 2 * (2 * Real.sqrt ((dOut : ℝ) * (dIn : ℝ))) := by simp [v]; ring
    rw [hv]
    have h2 : 2 * ‖H‖ ≤ 2 * (2 * Real.sqrt ((dOut : ℝ) * (dIn : ℝ))) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg t)
  have hpow : (2 * ‖H‖ * |t|) ^ d / (d.factorial : ℝ) ≤ (v * |t|) ^ d / (d.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hH_le d) (by positivity)
  have hexp : Real.exp (2 * ‖H‖ * |t|) ≤ Real.exp (v * |t|) :=
    Real.exp_le_exp.mpr hH_le
  have hprod :
      ((2 * ‖H‖ * |t|) ^ d / (d.factorial : ℝ)) * Real.exp (2 * ‖H‖ * |t|) ≤
        ((v * |t|) ^ d / (d.factorial : ℝ)) * Real.exp (v * |t|) :=
    mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity)
  calc
    ‖(U (-t) * X * U t) * Y - Y * (U (-t) * X * U t)‖
      ≤ 2 * ‖X‖ * ‖Y‖ * ((2 * ‖H‖ * |t|) ^ d / (d.factorial : ℝ)) * Real.exp (2 * ‖H‖ * |t|) := h1
    _ = 2 * ‖X‖ * ‖Y‖ *
          (((2 * ‖H‖ * |t|) ^ d / (d.factorial : ℝ)) * Real.exp (2 * ‖H‖ * |t|)) := by
        ring
    _ ≤ 2 * ‖X‖ * ‖Y‖ * (((v * |t|) ^ d / (d.factorial : ℝ)) * Real.exp (v * |t|)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 * ‖X‖ * ‖Y‖ * ((v * |t|) ^ d / (d.factorial : ℝ)) * Real.exp (v * |t|) := by ring

/-- If `R₁` is a closed subsystem disjoint from `R₂`, then `U_H(-t) X U_H(t)` strictly commutes with
`Y` for every 1-local `H` and all `t : ℝ`. -/
theorem commute_heisenberg_of_isClosedSubsystem {R₁ R₂ : Set G.Node}
    (hR₁ : G.IsClosedSubsystem R₁) (hdisj : Disjoint R₁ R₂)
    {H X Y : G.NodeHilbert →L[ℂ] G.NodeHilbert}
    (hH : G.IsOneLocal H) (hX : G.SupportedIn R₁ X) (hY : G.SupportedIn R₂ Y) (t : ℝ) :
    let U : ℝ → (G.NodeHilbert →L[ℂ] G.NodeHilbert) :=
      fun s ↦ NormedSpace.exp (((s : ℂ) * Complex.I) • H)
    Commute (U (-t) * X * U t) Y := by
  intro U
  let A : G.NodeHilbert →L[ℂ] G.NodeHilbert := ((-(t : ℂ)) * Complex.I) • H
  have hA_loc : G.IsOneLocal A := G.isOneLocal_smul _ hH
  have hU_neg : U (-t) = NormedSpace.exp A := by simp only [U, A, Complex.ofReal_neg]
  have hU_pos : U t = NormedSpace.exp (-A) := by
    have hneg : -A = ((t : ℂ) * Complex.I) • H := by simp [A]
    rw [hneg]
  have hHeis : U (-t) * X * U t = NormedSpace.exp (G.adOp A) X := by
    rw [hU_neg, hU_pos, G.exp_adOp_apply]
  have hsum : HasSum (fun n : ℕ ↦ G.adOp Y (((n.factorial : ℂ)⁻¹ • (G.adOp A ^ n)) X))
      (G.adOp Y (NormedSpace.exp (G.adOp A) X)) := by
    have h0 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (G.adOp A ^ n)) X)
        (NormedSpace.exp (G.adOp A) X) :=
      (hasSum_exp_complex (G.adOp A)).map
        (ContinuousLinearMap.apply ℂ _ X) (ContinuousLinearMap.apply ℂ _ X).continuous
    exact h0.map (G.adOp Y) (G.adOp Y).continuous
  have hzero : ∀ n : ℕ, G.adOp Y (((n.factorial : ℂ)⁻¹ • (G.adOp A ^ n)) X) = 0 := by
    intro n
    have hsupp : G.SupportedIn R₁ ((G.adOp A ^ n) X) := by
      have hs := G.supportedIn_adOp_pow_of_isOneLocal hA_loc hX n
      rwa [G.thicken_eq_of_isClosedSubsystem hR₁ n] at hs
    have h1 : Y * (G.adOp A ^ n) X = 0 :=
      G.mul_eq_zero_of_supportedIn_disjoint hdisj.symm hY hsupp
    have h2 : (G.adOp A ^ n) X * Y = 0 :=
      G.mul_eq_zero_of_supportedIn_disjoint hdisj hsupp hY
    simp only [smul_apply, map_smul, adOp_apply, h1, h2, sub_self, smul_zero]
  have hsum0 : HasSum (fun n : ℕ ↦ G.adOp Y (((n.factorial : ℂ)⁻¹ • (G.adOp A ^ n)) X)) 0 := by
    simp_rw [hzero]
    exact hasSum_zero
  have had0 : G.adOp Y (NormedSpace.exp (G.adOp A) X) = 0 := hsum.unique hsum0
  rw [adOp_apply, ← hHeis, sub_eq_zero] at had0
  exact had0.symm

end LiebRobinsonBound

end DirectedMultigraph
