module

public import BoundedSystem.QuantumMechanics
public import BoundedSystem.ContinuumLimit
public import BoundedSystem.SpectralSymmetry

/-!
This module combines the previous theorems into a derivation of an algebraic and continuum quantum
field theory inside any `BoundedSystem` `B`:

- Using `B.exists_matrixUnits` and `B.trivial_center`, every non-zero orthogonal projection `P` has
  trivial corner center, upgrading Einstein locality (`LocalNet`) to Haag duality
  `algComplement (B.localizedSubalgebra P hP) = B.localizedSubalgebra (1 - P) hP.complement` and
  bicommutant closure `algCompletion (B.localizedSubalgebra P hP) = ...` on every causal region,
  while proving single-slice subalgebras alone cannot generate `⊤` when `B.fwd ≠ 0`.
- Local unitary evolutions `B.unitaryEvol H t` remain inside `B.pastLayerNet.region I` whenever
  `H ∈ B.pastLayerNet.region I`, and spacelike (disjoint) local evolutions commute both at the
  unitary and Heisenberg automorphism levels.
- Both the symmetric vacuum `B.tracial` and KMS state `B.propagatorState` have separating GNS cyclic
  vectors, closed directed vacuum loops vanish (`B.tracial (B.fwdPropagator z) = 1`), 2-point Green
  functions satisfy Schwinger–Dyson equations, and the Pauli–Jordan causal propagator
  `B.causalPropagator z` vanishes between mutually causally uncoupled regions.
- The combined `CT` automorphism `B.ctAut = B.flipAut.trans B.signAut` completes the Klein
  four-group, `B.signAut` acts strictly locally inside every region algebra
  `B.pastLayerNet.region I` while `B.ctAut` swaps past and future nets, and `signAut`-odd field
  insertions obey Furry-type odd-correlator vanishing.
- On `chainModel (n + 1)`, the 2-point propagator susceptibility converges as `n → ∞` to the free
  pole `(1 - ‖z‖ ^ 2)⁻¹` for `‖z‖ < 1` while diverging linearly as `(n + 2) / 2 → ∞` at the critical
  point `z = 1`; in any `BoundedSystem` or sequence with positive branching density `ρ`, the 2-point
  susceptibility stays uniformly bounded up to radius `Real.exp (ρ / 2)` (including `‖z‖ = 1`).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open Filter

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- If `P ≠ 0` is a projection and `b` supported on `P` commutes with `P * y * P` for all `y`, then
`b = c • P`. -/
theorem corner_center_eq_smul_of_ne_zero {P b : B.Alg} (_hP : IsProjection P) (hP0 : P ≠ 0)
    (hPb : P * b = b) (hbP : b * P = b)
    (hcomm : ∀ y : B.Alg, b * (P * y * P) = (P * y * P) * b) :
    ∃ c : ℂ, b = c • P := by
  have hswap : ∀ w : B.Alg, b * w * P = P * w * b := by
    intro w
    calc
      b * w * P = (b * P) * w * P := by rw [hbP]
      _ = b * (P * w * P) := by simp only [mul_assoc]
      _ = (P * w * P) * b := hcomm w
      _ = P * w * (P * b) := by simp only [mul_assoc]
      _ = P * w * b := by rw [hPb]
  rcases B.exists_matrixUnits with ⟨n, _, E, _, hmul, hsum, _, hspan⟩
  rcases hspan P with ⟨c, hcP⟩
  have hex : ∃ i0 j0 : Fin n, c i0 j0 ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hP0
    rw [hcP]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hno i j, zero_smul]
  rcases hex with ⟨i0, j0, hc0⟩
  have hcorner : E i0 i0 * P * E j0 j0 = c i0 j0 • E i0 j0 := by
    rw [hcP, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i0]
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j0]
      · rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_left rfl, hmul, ite_eq_left rfl]
      · intro j _ hne_j
        rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_left rfl, hmul,
          ite_eq_right hne_j, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ j0) hmem
    · intro i _ hne_i
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_right (Ne.symm hne_i), zero_mul, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  let u : Fin n → B.Alg := fun k ↦ (c i0 j0)⁻¹ • E k i0
  let v : Fin n → B.Alg := fun k ↦ E j0 k
  have huv_one : ∑ k : Fin n, u k * P * v k = 1 := by
    have hterm : ∀ k : Fin n, u k * P * v k = E k k := by
      intro k
      dsimp only [u, v]
      have h1 : E k i0 * P * E j0 k = (E k i0 * E i0 i0) * P * (E j0 j0 * E j0 k) := by
        rw [hmul, ite_eq_left rfl, hmul, ite_eq_left rfl]
      have h2 : (E k i0 * E i0 i0) * P * (E j0 j0 * E j0 k) =
          E k i0 * (E i0 i0 * P * E j0 j0) * E j0 k := by simp only [mul_assoc]
      rw [smul_mul_assoc, smul_mul_assoc, h1, h2, hcorner, mul_smul_comm, smul_mul_assoc,
        smul_smul, inv_mul_cancel₀ hc0, one_smul, hmul, ite_eq_left rfl, hmul, ite_eq_left rfl]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, hsum]
  let z : B.Alg := ∑ k : Fin n, u k * b * v k
  have hzP : z * P = b := by
    dsimp only [z]
    rw [Finset.sum_mul]
    have hterm : ∀ k : Fin n, u k * b * v k * P = u k * P * v k * b := by
      intro k
      calc
        u k * b * v k * P = u k * (b * v k * P) := by simp only [mul_assoc]
        _ = u k * (P * v k * b) := by rw [hswap (v k)]
        _ = u k * P * v k * b := by simp only [mul_assoc]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_mul, huv_one, one_mul]
  have hcent : ∀ x : B.Alg, Commute z x := by
    intro x
    change z * x = x * z
    calc
      z * x = (z * x) * ∑ j : Fin n, u j * P * v j := by rw [huv_one, mul_one]
      _ = ∑ j : Fin n, ∑ k : Fin n, u k * (b * (v k * x * u j) * P) * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [z]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [mul_assoc]
      _ = ∑ j : Fin n, ∑ k : Fin n, (u k * P * v k) * (x * (u j * b * v j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hswap (v k * x * u j)]
        simp only [mul_assoc]
      _ = ∑ j : Fin n, (∑ k : Fin n, u k * P * v k) * (x * (u j * b * v j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = x * z := by
        dsimp only [z]
        simp only [huv_one, one_mul, ← Finset.mul_sum]
  rcases B.trivial_center z hcent with ⟨μ, hμ⟩
  refine ⟨μ, ?_⟩
  rw [← hzP, hμ, smul_mul_assoc, one_mul]

/-- For every non-zero orthogonal projection `P ≠ 0`, the causal complement of
`B.localizedSubalgebra P hP` is precisely the subalgebra localized on `1 - P`. -/
theorem algComplement_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) (hP0 : P ≠ 0) :
    algComplement (B.localizedSubalgebra P hP : Set B.Alg) =
      (B.localizedSubalgebra (1 - P) hP.complement : Set B.Alg) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hcommP : P * x = x * P := hx P (B.self_mem_localizedSubalgebra hP)
    let b : B.Alg := P * x * P
    have hPb : P * b = b := by simp only [b, ← mul_assoc, hP.1]
    have hbP : b * P = b := by simp only [b, mul_assoc, hP.1]
    have hb_Px : b = P * x := by
      dsimp only [b]
      rw [mul_assoc, ← hcommP, ← mul_assoc, hP.1]
    have hb_xP : b = x * P := hb_Px.trans hcommP
    have hcomm_corner : ∀ y : B.Alg, b * (P * y * P) = (P * y * P) * b := by
      intro y
      have hy := hx (P * y * P) (B.corner_mem_localizedSubalgebra hP y)
      have hP_PyP : P * (P * y * P) = P * y * P := by
        calc
          P * (P * y * P) = (P * P) * y * P := by simp only [mul_assoc]
          _ = P * y * P := by rw [hP.1]
      calc
        b * (P * y * P) = (x * P) * (P * y * P) := by rw [hb_xP]
        _ = x * (P * (P * y * P)) := by simp only [mul_assoc]
        _ = x * (P * y * P) := by rw [hP_PyP]
        _ = (P * y * P) * x := hy.symm
        _ = ((P * y) * (P * P)) * x := by rw [hP.1]
        _ = (P * y * P) * (P * x) := by simp only [mul_assoc]
        _ = (P * y * P) * b := by rw [← hb_Px]
    rcases B.corner_center_eq_smul_of_ne_zero hP hP0 hPb hbP hcomm_corner with ⟨c, hc⟩
    have hPx : P * x = c • P := by
      have h1 : P * x = b := by dsimp only [b]; rw [hcommP, mul_assoc, hP.1]
      exact h1.trans hc
    have hxP : x * P = c • P := hcommP.symm.trans hPx
    have hsub : 1 - (1 - P) = P := sub_sub_self 1 P
    exact ⟨c, by rw [hsub, hPx], by rw [hsub, hxP]⟩
  · exact B.localizedSubalgebra_subset_algComplement hP.complement hP hP.complement_mul

/-- Every projection-localized subalgebra is its own algebraic causal completion (a finite-type von
Neumann subalgebra). -/
theorem algCompletion_localizedSubalgebra {P : B.Alg} (hP : IsProjection P) :
    algCompletion (B.localizedSubalgebra P hP : Set B.Alg) =
      (B.localizedSubalgebra P hP : Set B.Alg) := by
  by_cases hP0 : P = 0
  · subst hP0
    have h0 : B.localizedSubalgebra 0 hP = ⊥ :=
      (B.localizedSubalgebra_congr hP B.isProjection_zero rfl).trans B.localizedSubalgebra_zero
    rw [h0]
    apply Set.Subset.antisymm _ (subset_algCompletion _)
    intro x hx
    have hcent : ∀ y : B.Alg, Commute x y := by
      intro y
      have hy : y ∈ algComplement ((⊥ : StarSubalgebra ℂ B.Alg) : Set B.Alg) := by
        rintro a ⟨c, rfl⟩
        exact Algebra.commutes c y
      exact (hx y hy).symm
    rcases B.trivial_center x hcent with ⟨c, rfl⟩
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (⊥ : StarSubalgebra ℂ B.Alg).algebraMap_mem' c
  · by_cases hP1 : P = 1
    · subst hP1
      have h1 : B.localizedSubalgebra 1 hP = ⊤ :=
        (B.localizedSubalgebra_congr hP B.isProjection_one rfl).trans B.localizedSubalgebra_one
      rw [h1]
      exact Set.Subset.antisymm (fun _ _ ↦ trivial) (subset_algCompletion _)
    · have hPc0 : 1 - P ≠ 0 := fun h ↦ hP1 (sub_eq_zero.mp h).symm
      unfold algCompletion
      rw [B.algComplement_localizedSubalgebra hP hP0,
        B.algComplement_localizedSubalgebra hP.complement hPc0]
      exact congrArg SetLike.coe
        (B.localizedSubalgebra_congr hP.complement.complement hP (sub_sub_self 1 P))

/-- Complement identity for past region projections across `Finset.range B.causalDepth`. -/
theorem pastRegionProj_sdiff_range (I : Finset ℕ) :
    B.pastRegionProj (Finset.range B.causalDepth \ I) = 1 - B.pastRegionProj I := by
  have hinter : B.pastRegionProj I = B.pastRegionProj (I ∩ Finset.range B.causalDepth) := by
    unfold pastRegionProj
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun k hkI hknot ↦ ?_
    have hge : B.causalDepth ≤ k := by
      by_contra hlt
      exact hknot (Finset.mem_inter.mpr ⟨hkI, Finset.mem_range.mpr (by omega)⟩)
    exact B.pastLayerProj_eq_zero_of_causalDepth_le hge
  have hdisj : Disjoint (Finset.range B.causalDepth \ I) (I ∩ Finset.range B.causalDepth) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      (Finset.mem_sdiff.mp hk1).2 (Finset.mem_inter.mp hk2).1
  have hunion : (Finset.range B.causalDepth \ I) ∪ (I ∩ Finset.range B.causalDepth) =
      Finset.range B.causalDepth := by
    ext k
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsum : B.pastRegionProj (Finset.range B.causalDepth \ I) + B.pastRegionProj I = 1 := by
    rw [hinter]
    unfold pastRegionProj
    rw [← Finset.sum_union hdisj, hunion, ← pastRegionProj, B.pastRegionProj_range_causalDepth]
  exact eq_sub_of_add_eq hsum

/-- For every active region (`pastRegionProj I ≠ 0`), the commutant of `B.pastLayerNet.region I`
equals `B.pastLayerNet.region (range d \ I)`. -/
theorem pastLayerNet_haag_duality {I : Finset ℕ} (hI : B.pastRegionProj I ≠ 0) :
    algComplement (B.pastLayerNet.region I : Set B.Alg) =
      (B.pastLayerNet.region (Finset.range B.causalDepth \ I) : Set B.Alg) := by
  change algComplement (B.localizedSubalgebra (B.pastRegionProj I)
      (B.isProjection_pastRegionProj I) : Set B.Alg) =
    (B.localizedSubalgebra (B.pastRegionProj (Finset.range B.causalDepth \ I))
      (B.isProjection_pastRegionProj _) : Set B.Alg)
  rw [B.algComplement_localizedSubalgebra (B.isProjection_pastRegionProj I) hI]
  exact congrArg SetLike.coe (B.localizedSubalgebra_congr
    (B.isProjection_pastRegionProj I).complement
    (B.isProjection_pastRegionProj (Finset.range B.causalDepth \ I))
    (B.pastRegionProj_sdiff_range I).symm)

/-- Every local region algebra `B.pastLayerNet.region I` is bicommutant-closed (`A(I)'' = A(I)`). -/
theorem algCompletion_pastLayerNet (I : Finset ℕ) :
    algCompletion (B.pastLayerNet.region I : Set B.Alg) = (B.pastLayerNet.region I : Set B.Alg) :=
  B.algCompletion_localizedSubalgebra (B.isProjection_pastRegionProj I)

/-- Every local region algebra `B.futureLayerNet.region I` is bicommutant-closed. -/
theorem algCompletion_futureLayerNet (I : Finset ℕ) :
    algCompletion (B.futureLayerNet.region I : Set B.Alg) =
      (B.futureLayerNet.region I : Set B.Alg) :=
  B.algCompletion_localizedSubalgebra (B.isProjection_futureRegionProj I)

/-- The join of all single-layer algebras `B.pastLayerNet.region {k}` is strictly smaller than `⊤`
if and only if `B.Alg` is non-commutative. -/
theorem iSup_singleton_pastLayerNet_ne_top_iff :
    (⨆ k : ℕ, B.pastLayerNet.region {k}) ≠ ⊤ ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine top_unique fun x _ ↦ ?_
    rcases B.exists_smul_one_iff_commute.mpr hall x with ⟨c, rfl⟩
    exact (⨆ k : ℕ, B.pastLayerNet.region {k}).smul_mem
      (⨆ k : ℕ, B.pastLayerNet.region {k}).one_mem c
  · intro hnc
    have hf : B.fwd ≠ 0 := B.exists_not_commute_iff_fwd_ne_zero.mp hnc
    let D : StarSubalgebra ℂ B.Alg :=
      { carrier := { x : B.Alg | B.pastPinch x = x }
        mul_mem' := fun {a b} ha hb ↦ by
          change B.pastPinch a = a at ha
          change B.pastPinch b = b at hb
          change B.pastPinch (a * b) = a * b
          rw [B.pastPinch_eq_self_iff_commute] at ha hb ⊢
          intro k
          exact (ha k).mul_right (hb k)
        one_mem' := B.pastPinch_one
        add_mem' := fun {a b} ha hb ↦ by
          change B.pastPinch (a + b) = a + b
          rw [B.pastPinch_add, ha, hb]
        zero_mem' := B.pastPinch_zero
        algebraMap_mem' := fun c ↦ by
          change B.pastPinch (algebraMap ℂ B.Alg c) = algebraMap ℂ B.Alg c
          rw [Algebra.algebraMap_eq_smul_one, B.pastPinch_smul, B.pastPinch_one]
        star_mem' := fun {a} ha ↦ by
          change B.pastPinch (star a) = star a
          rw [B.pastPinch_star, ha] }
    have hle : (⨆ k : ℕ, B.pastLayerNet.region {k}) ≤ D := by
      refine iSup_le fun k x hx ↦ ?_
      change B.pastPinch x = x
      rw [B.pastPinch_eq_self_iff_commute]
      intro j
      by_cases hjk : j = k
      · subst hjk
        have hsingle : B.pastRegionProj {j} = B.pastLayerProj j := by
          simp [pastRegionProj]
        have hcomm := B.commute_of_mem_localizedSubalgebra (B.isProjection_pastRegionProj {j}) hx
        rwa [hsingle] at hcomm
      · have hdisj : Disjoint ({j} : Finset ℕ) ({k} : Finset ℕ) := by simp [hjk]
        have hPj : B.pastLayerProj j ∈ B.pastLayerNet.region {j} :=
          B.pastLayerProj_mem_pastLayerNet j
        exact (B.pastLayerNet_isEinsteinLocal hdisj hPj x hx).symm
    intro htop
    have hfwd_mem : B.fwd ∈ D := hle (by rw [htop]; trivial)
    change B.pastPinch B.fwd = B.fwd at hfwd_mem
    rw [B.pastPinch_fwd] at hfwd_mem
    exact hf hfwd_mem.symm

/-- Any Hamiltonian localized in `B.pastLayerNet.region I` generates unitaries strictly inside
`B.pastLayerNet.region I` at all times `t : ℝ` (via Haag bicommutant closure). -/
theorem unitaryEvol_mem_pastLayerNet {I : Finset ℕ} {H : B.Alg}
    (hH : H ∈ B.pastLayerNet.region I) (t : ℝ) :
    B.unitaryEvol H t ∈ B.pastLayerNet.region I := by
  have hmem : B.unitaryEvol H t ∈ algCompletion (B.pastLayerNet.region I : Set B.Alg) := by
    intro y hy
    exact (B.commute_unitaryEvol_of_commute (hy H hH) t).symm
  rwa [B.algCompletion_pastLayerNet I] at hmem

/-- Local Heisenberg evolution generated by `H ∈ B.pastLayerNet.region I` leaves the local algebra
`B.pastLayerNet.region I` invariant. -/
theorem heisenbergEvol_mem_pastLayerNet {I : Finset ℕ} {H X : B.Alg} (hH : IsSelfAdjoint H)
    (hH_mem : H ∈ B.pastLayerNet.region I) (hX_mem : X ∈ B.pastLayerNet.region I) (t : ℝ) :
    B.heisenbergEvol H hH t X ∈ B.pastLayerNet.region I := by
  rw [B.heisenbergEvol_apply]
  exact mul_mem (mul_mem (B.unitaryEvol_mem_pastLayerNet hH_mem t) hX_mem)
    (B.unitaryEvol_mem_pastLayerNet hH_mem (-t))

/-- Local Hamiltonians in disjoint regions `Disjoint I J` generate commuting unitary groups at all
times `s, t : ℝ`. -/
theorem commute_unitaryEvol_of_disjoint_pastLayerNet {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H₁ H₂ : B.Alg} (hH₁ : H₁ ∈ B.pastLayerNet.region I) (hH₂ : H₂ ∈ B.pastLayerNet.region J)
    (s t : ℝ) :
    Commute (B.unitaryEvol H₁ s) (B.unitaryEvol H₂ t) := by
  have hU₁ : B.unitaryEvol H₁ s ∈ B.pastLayerNet.region I := B.unitaryEvol_mem_pastLayerNet hH₁ s
  have hU₂ : B.unitaryEvol H₂ t ∈ B.pastLayerNet.region J := B.unitaryEvol_mem_pastLayerNet hH₂ t
  exact (B.pastLayerNet_isEinsteinLocal hdisj hU₁ _ hU₂).symm

/-- Local Heisenberg evolutions on disjoint causal regions commute on all observables
`X : B.Alg`. -/
theorem heisenbergEvol_comm_of_disjoint_pastLayerNet {I J : Finset ℕ} (hdisj : Disjoint I J)
    {H₁ H₂ : B.Alg} (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂)
    (h₁ : H₁ ∈ B.pastLayerNet.region I) (h₂ : H₂ ∈ B.pastLayerNet.region J)
    (s t : ℝ) (X : B.Alg) :
    B.heisenbergEvol H₁ hH₁ s (B.heisenbergEvol H₂ hH₂ t X) =
      B.heisenbergEvol H₂ hH₂ t (B.heisenbergEvol H₁ hH₁ s X) := by
  have hc1 := B.commute_unitaryEvol_of_disjoint_pastLayerNet hdisj h₁ h₂ s t
  have hc2 := B.commute_unitaryEvol_of_disjoint_pastLayerNet hdisj h₁ h₂ (-s) (-t)
  rw [B.heisenbergEvol_apply, B.heisenbergEvol_apply, B.heisenbergEvol_apply,
    B.heisenbergEvol_apply]
  calc
    B.unitaryEvol H₁ s * (B.unitaryEvol H₂ t * X * B.unitaryEvol H₂ (-t)) * B.unitaryEvol H₁ (-s)
      = (B.unitaryEvol H₁ s * B.unitaryEvol H₂ t) * X *
          (B.unitaryEvol H₂ (-t) * B.unitaryEvol H₁ (-s)) := by simp only [mul_assoc]
    _ = (B.unitaryEvol H₂ t * B.unitaryEvol H₁ s) * X *
          (B.unitaryEvol H₁ (-s) * B.unitaryEvol H₂ (-t)) := by rw [hc1.eq, hc2.symm.eq]
    _ = B.unitaryEvol H₂ t * (B.unitaryEvol H₁ s * X * B.unitaryEvol H₁ (-s)) *
          B.unitaryEvol H₂ (-t) := by simp only [mul_assoc]

/-- The symmetric vacuum cyclic vector `Ω_τ` is separating for `B.Alg` (Reeh–Schlieder separating
property). -/
theorem tracial_vacuum_separating (a : B.Alg) :
    B.tracial.gnsStarAlgHom a (gnsCyclicVector B.tracial) = 0 ↔ a = 0 :=
  ⟨fun h ↦ B.gnsOrbitMap_injective (by simpa [gnsOrbitMap_apply] using h),
    fun h ↦ by rw [h, map_zero, zero_apply]⟩

/-- The causal KMS vacuum cyclic vector `Ω_K` of `B.propagatorState` is separating for `B.Alg`. -/
theorem propagatorState_vacuum_separating (a : B.Alg) :
    B.propagatorState.gnsStarAlgHom a (gnsCyclicVector B.propagatorState) = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hsq : ‖B.propagatorState.gnsStarAlgHom a (gnsCyclicVector B.propagatorState)‖ ^ 2 =
        (B.propagatorState (star a * a)).re :=
      gns_norm_sq B.propagatorState a
    rw [h, norm_zero, zero_pow (by norm_num)] at hsq
    have hpos : (0 : ℂ) ≤ B.propagatorState (star a * a) := by
      simpa using B.propagatorState.monotone' (star_mul_self_nonneg a)
    have him : (B.propagatorState (star a * a)).im = 0 := (Complex.le_def.mp hpos).2.symm
    exact B.isFaithful_propagatorState a (Complex.ext hsq.symm him)
  · intro h
    rw [h, map_zero, zero_apply]

/-- The vacuum trace of `B.fwdPropagator z` equals `1` identically for all couplings `z : ℂ`. -/
@[simp]
theorem tracial_fwdPropagator (z : ℂ) : B.tracial (B.fwdPropagator z) = 1 := by
  rw [← B.tracial_pastPinch (B.fwdPropagator z), B.pastPinch_fwdPropagator, B.tracial_one]

@[simp]
theorem tracial_bwdPropagator (z : ℂ) : B.tracial (B.bwdPropagator z) = 1 := by
  rw [bwdPropagator, B.tracial_flipAut, B.tracial_fwdPropagator]

@[simp]
theorem tracial_causalPropagator (z : ℂ) : B.tracial (B.causalPropagator z) = 0 := by
  rw [causalPropagator, map_sub, B.tracial_fwdPropagator, B.tracial_bwdPropagator, sub_self]

/-- Symmetric-vacuum 2-point retarded Green function `G₂(z; X, Y) = τ(X * G_fwd(z) * Y)`. -/
noncomputable def twoPointFwd (z : ℂ) (X Y : B.Alg) : ℂ :=
  B.tracial (X * B.fwdPropagator z * Y)

/-- KMS 2-point retarded Green function `G₂^KMS(z; X, Y) = ω_K(X * G_fwd(z) * Y)`. -/
noncomputable def kmsTwoPointFwd (z : ℂ) (X Y : B.Alg) : ℂ :=
  B.propagatorState (X * B.fwdPropagator z * Y)

/-- Left Schwinger–Dyson equation for the symmetric-vacuum 2-point Green function. -/
theorem twoPointFwd_schwinger_dyson (z : ℂ) (X Y : B.Alg) :
    B.twoPointFwd z X Y = B.tracial (X * Y) + z * B.twoPointFwd z (X * B.fwd) Y := by
  unfold twoPointFwd
  conv_lhs => rw [B.fwdPropagator_dyson_left z]
  rw [mul_add, mul_one, add_mul, map_add, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  simp only [mul_assoc]

/-- Left Schwinger–Dyson equation for the KMS 2-point Green function. -/
theorem kmsTwoPointFwd_schwinger_dyson (z : ℂ) (X Y : B.Alg) :
    B.kmsTwoPointFwd z X Y = B.propagatorState (X * Y) + z * B.kmsTwoPointFwd z (X * B.fwd) Y := by
  unfold kmsTwoPointFwd
  conv_lhs => rw [B.fwdPropagator_dyson_left z]
  rw [mul_add, mul_one, add_mul, map_add, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  simp only [mul_assoc]

/-- Whenever `J` has no directed causal path into `I`, the retarded propagator block
`P_I * G_fwd(z) * P_J` vanishes for all `z : ℂ`. -/
theorem pastRegionProj_mul_fwdPropagator_eq_zero_of_uncoupled {I J : Finset ℕ}
    (h : ∀ k < B.causalDepth, ¬ B.causallyCoupled k I J) (z : ℂ) :
    B.pastRegionProj I * B.fwdPropagator z * B.pastRegionProj J = 0 := by
  rw [B.fwdPropagator_eq_sum z, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hnot : B.pastRegionProj I * B.fwd ^ k * B.pastRegionProj J = 0 :=
    not_not.mp (h k (Finset.mem_range.mp hk))
  rw [mul_smul_comm, smul_mul_assoc, hnot, smul_zero]

/-- Between mutually causally uncoupled regions `I` and `J`, `P_I * Δ(z) * P_J = 0` for every
coupling `z : ℂ`. -/
theorem pastRegionProj_mul_causalPropagator_eq_zero_of_uncoupled {I J : Finset ℕ}
    (hIJ : ∀ k < B.causalDepth, ¬ B.causallyCoupled k I J)
    (hJI : ∀ k < B.causalDepth, ¬ B.causallyCoupled k J I) (z : ℂ) :
    B.pastRegionProj I * B.causalPropagator z * B.pastRegionProj J = 0 := by
  have hfwd := B.pastRegionProj_mul_fwdPropagator_eq_zero_of_uncoupled hIJ z
  have hbwd_adj := B.pastRegionProj_mul_fwdPropagator_eq_zero_of_uncoupled hJI (star z)
  have hbwd : B.pastRegionProj I * B.bwdPropagator z * B.pastRegionProj J = 0 := by
    have hs := congrArg star hbwd_adj
    rw [star_mul, star_mul, (B.isProjection_pastRegionProj I).2.star_eq,
      (B.isProjection_pastRegionProj J).2.star_eq, B.star_fwdPropagator, star_star,
      star_zero B.Alg] at hs
    simpa only [mul_assoc] using hs
  rw [causalPropagator, mul_sub, sub_mul, hfwd, hbwd, sub_zero]

/-- Combined `CT` (CPT-like) involutive `*-automorphism` `B.ctAut = B.flipAut.trans B.signAut`. -/
def ctAut : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
  B.flipAut.trans B.signAut

@[simp]
theorem ctAut_apply (x : B.Alg) : B.ctAut x = B.signAut (B.flipAut x) :=
  rfl

@[simp]
theorem ctAut_ctAut (x : B.Alg) : B.ctAut (B.ctAut x) = x := by
  rw [ctAut_apply, ctAut_apply, ← B.flipAut_signAut_comm, B.signAut_signAut, B.flipAut_flipAut]

theorem flipAut_ctAut (x : B.Alg) : B.flipAut (B.ctAut x) = B.signAut x := by
  rw [ctAut_apply, ← B.flipAut_signAut_comm, B.flipAut_flipAut]

theorem signAut_ctAut (x : B.Alg) : B.signAut (B.ctAut x) = B.flipAut x := by
  rw [ctAut_apply, B.signAut_signAut]

@[simp]
theorem ctAut_fwd : B.ctAut B.fwd = -B.bwd := by
  rw [ctAut_apply, B.flipAut_fwd, star_fwd, B.signAut_bwd]

@[simp]
theorem ctAut_bwd : B.ctAut B.bwd = -B.fwd := by
  rw [ctAut_apply, B.flipAut_bwd, B.signAut_fwd]

@[simp]
theorem ctAut_fluxGen : B.ctAut B.fluxGen = B.fluxGen := by
  rw [ctAut_apply, B.flipAut_fluxGen, map_neg, B.signAut_fluxGen, neg_neg]

@[simp]
theorem ctAut_symGen : B.ctAut B.symGen = -B.symGen := by
  rw [ctAut_apply, B.flipAut_symGen, B.signAut_symGen]

@[simp]
theorem ctAut_causalTimeOp : B.ctAut B.causalTimeOp = -B.causalTimeOp := by
  rw [ctAut_apply, B.flipAut_causalTimeOp, map_neg, B.signAut_causalTimeOp]

@[simp]
theorem tracial_ctAut (x : B.Alg) : B.tracial (B.ctAut x) = B.tracial x := by
  rw [ctAut_apply, B.tracial_signAut, B.tracial_flipAut]

theorem signAut_fwdPropagator (z : ℂ) :
    B.signAut (B.fwdPropagator z) = B.fwdPropagator (-z) := by
  rw [B.fwdPropagator_eq_sum z, B.fwdPropagator_eq_sum (-z), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_pow, B.signAut_fwd]
  have hpow : (-z) ^ k • B.fwd ^ k = z ^ k • (-B.fwd) ^ k := by
    have h1 : -z = (-1 : ℂ) * z := by ring
    have h2 : -B.fwd = (-1 : ℂ) • B.fwd := (neg_one_smul ℂ B.fwd).symm
    rw [h1, h2, mul_pow, smul_pow, smul_smul, mul_comm ((-1 : ℂ) ^ k) (z ^ k)]
  exact hpow.symm

theorem ctAut_fwdPropagator (z : ℂ) :
    B.ctAut (B.fwdPropagator z) = B.bwdPropagator (-z) := by
  rw [ctAut_apply, B.flipAut_fwdPropagator, bwdPropagator, ← B.flipAut_signAut_comm,
    B.signAut_fwdPropagator]
  rfl

/-- Charge/flux parity maps every local past-region algebra `B.pastLayerNet.region I` onto
itself. -/
theorem pastLayerNet_map_signAut (I : Finset ℕ) :
    (B.pastLayerNet.region I).map B.signAut.toStarAlgHom = B.pastLayerNet.region I := by
  ext x
  simp only [StarSubalgebra.mem_map]
  constructor
  · rintro ⟨a, ⟨c, hla, hra⟩, rfl⟩
    refine ⟨c, ?_, ?_⟩
    · have h := congrArg B.signAut hla
      simpa [map_mul, map_sub, map_one, map_smul, B.signAut_pastRegionProj] using h
    · have h := congrArg B.signAut hra
      simpa [map_mul, map_sub, map_one, map_smul, B.signAut_pastRegionProj] using h
  · rintro ⟨c, hlx, hrx⟩
    refine ⟨B.signAut x, ⟨c, ?_, ?_⟩, B.signAut_signAut x⟩
    · have h := congrArg B.signAut hlx
      simpa [map_mul, map_sub, map_one, map_smul, B.signAut_pastRegionProj,
        B.signAut_signAut] using h
    · have h := congrArg B.signAut hrx
      simpa [map_mul, map_sub, map_one, map_smul, B.signAut_pastRegionProj,
        B.signAut_signAut] using h

/-- Strict locality of `B.signAut` (`C`) on future-region algebras. -/
theorem futureLayerNet_map_signAut (I : Finset ℕ) :
    (B.futureLayerNet.region I).map B.signAut.toStarAlgHom = B.futureLayerNet.region I := by
  ext x
  simp only [StarSubalgebra.mem_map]
  constructor
  · rintro ⟨a, ⟨c, hla, hra⟩, rfl⟩
    refine ⟨c, ?_, ?_⟩
    · have h := congrArg B.signAut hla
      simpa [map_mul, map_sub, map_one, map_smul, B.signAut_futureRegionProj] using h
    · have h := congrArg B.signAut hra
      simpa [map_mul, map_sub, map_one, map_smul, B.signAut_futureRegionProj] using h
  · rintro ⟨c, hlx, hrx⟩
    refine ⟨B.signAut x, ⟨c, ?_, ?_⟩, B.signAut_signAut x⟩
    · have h := congrArg B.signAut hlx
      simpa [map_mul, map_sub, map_one, map_smul, B.signAut_futureRegionProj,
        B.signAut_signAut] using h
    · have h := congrArg B.signAut hrx
      simpa [map_mul, map_sub, map_one, map_smul, B.signAut_futureRegionProj,
        B.signAut_signAut] using h

/-- `B.ctAut` maps every past causal-region algebra onto the corresponding future causal-region
algebra. -/
theorem pastLayerNet_map_ctAut (I : Finset ℕ) :
    (B.pastLayerNet.region I).map B.ctAut.toStarAlgHom = B.futureLayerNet.region I := by
  have hcomp : B.ctAut.toStarAlgHom = B.signAut.toStarAlgHom.comp B.flipAut.toStarAlgHom := rfl
  have hflip : (B.pastLayerNet.region I).map B.flipAut.toStarAlgHom = B.futureLayerNet.region I :=
    congrArg (fun N ↦ N.region I) B.pastLayerNet_mapFlipAut
  rw [hcomp, ← StarSubalgebra.map_map, hflip, B.futureLayerNet_map_signAut]

/-- For any `signAut`-even background observable `E` and three `signAut`-odd field operators
`X, Y, Z`, `B.tracial (E * X * Y * Z) = 0`. -/
theorem tracial_three_point_eq_zero_of_signAut_odd {E X Y Z : B.Alg}
    (hE : B.signAut E = E) (hX : B.signAut X = -X) (hY : B.signAut Y = -Y)
    (hZ : B.signAut Z = -Z) :
    B.tracial (E * X * Y * Z) = 0 := by
  have hinv := B.tracial_signAut (E * X * Y * Z)
  have hneg : B.signAut (E * X * Y * Z) = -(E * X * Y * Z) := by
    rw [map_mul, map_mul, map_mul, hE, hX, hY, hZ]
    noncomm_ring
  rw [hneg, map_neg] at hinv
  have h2 : (2 : ℂ) * B.tracial (E * X * Y * Z) = 0 := by
    rw [two_mul]
    calc
      B.tracial (E * X * Y * Z) + B.tracial (E * X * Y * Z)
        = -B.tracial (E * X * Y * Z) + B.tracial (E * X * Y * Z) := by rw [hinv]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Whenever `Odd (j + k)`, `B.tracial (B.bwd ^ j * B.fwd ^ k) = 0` in every `BoundedSystem`. -/
theorem tracial_bwd_pow_mul_fwd_pow_eq_zero_of_odd {j k : ℕ} (hodd : Odd (j + k)) :
    B.tracial (B.bwd ^ j * B.fwd ^ k) = 0 := by
  have hinv := B.tracial_signAut (B.bwd ^ j * B.fwd ^ k)
  have hneg : B.signAut (B.bwd ^ j * B.fwd ^ k) = -(B.bwd ^ j * B.fwd ^ k) := by
    rw [map_mul, map_pow, map_pow, B.signAut_bwd, B.signAut_fwd]
    have h1 : (-B.bwd) ^ j = (-1 : ℂ) ^ j • B.bwd ^ j := by
      rw [← neg_one_smul ℂ B.bwd, smul_pow]
    have h2 : (-B.fwd) ^ k = (-1 : ℂ) ^ k • B.fwd ^ k := by
      rw [← neg_one_smul ℂ B.fwd, smul_pow]
    rw [h1, h2, smul_mul_smul_comm, ← pow_add, Odd.neg_one_pow hodd, neg_one_smul]
  rw [hneg, map_neg] at hinv
  have h2 : (2 : ℂ) * B.tracial (B.bwd ^ j * B.fwd ^ k) = 0 := by
    rw [two_mul]
    calc
      B.tracial (B.bwd ^ j * B.fwd ^ k) + B.tracial (B.bwd ^ j * B.fwd ^ k)
        = -B.tracial (B.bwd ^ j * B.fwd ^ k) + B.tracial (B.bwd ^ j * B.fwd ^ k) := by rw [hinv]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem inner_chainOp_pow_stdBasis (n j k : ℕ) (i : Fin n) :
    ⟪(chainOp n ^ j) (stdBasis n i), (chainOp n ^ k) (stdBasis n i)⟫_ℂ =
      if j = k ∧ k ≤ i.val then 1 else 0 := by
  rw [chainOp_pow_basis, chainOp_pow_basis]
  by_cases hj : j ≤ i.val
  · by_cases hk : k ≤ i.val
    · rw [dite_eq_left hj, dite_eq_left hk, inner_stdBasis]
      by_cases hjk : j = k
      · subst hjk
        simp [hk]
      · have hne : (⟨i.val - j, by omega⟩ : Fin n) ≠ ⟨i.val - k, by omega⟩ := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          omega
        simp [hjk, hne]
    · rw [dite_eq_left hj, dite_eq_right hk, inner_zero_right]
      simp [hk]
  · rw [dite_eq_right hj, inner_zero_left]
    have hnot : ¬ (j = k ∧ k ≤ i.val) := by
      rintro ⟨rfl, hk⟩
      exact hj hk
    simp [hnot]

private theorem card_fin_le_val (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val).card = m - k := by
  by_cases hkm : k = m
  · subst hkm
    rw [Nat.sub_self, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    omega
  · have hm_pos : 0 < m := by omega
    apply le_antisymm
    · have hinj : (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val).card ≤
          (Finset.range (m - k)).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin m ↦ i.val - k)
          (fun i hi ↦ ?_) (fun a ha b hb h ↦ ?_)
        · have hle := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by dsimp only; omega)
        · have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by dsimp only at h; omega)
      simpa using hinj
    · have hinj : (Finset.range (m - k)).card ≤
          (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val).card := by
        refine Finset.card_le_card_of_injOn
          (fun r : ℕ ↦ (⟨if k + r < m then k + r else 0, by split_ifs with h <;> omega⟩ : Fin m))
          (fun r hr ↦ ?_) (fun a ha b hb h ↦ ?_)
        · have hlt : r < m - k := Finset.mem_range.mp hr
          have hkr : k + r < m := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only
          rw [ite_eq_left hkr]
          omega
        · have ha' : a < m - k := Finset.mem_range.mp ha
          have hb' : b < m - k := Finset.mem_range.mp hb
          have hka : k + a < m := by omega
          have hkb : k + b < m := by omega
          have hv := congrArg Fin.val h
          dsimp only at hv
          rw [ite_eq_left hka, ite_eq_left hkb] at hv
          omega
      simpa using hinj

/-- Finite-depth 2-point propagator susceptibility on `chainModel (n + 1)`. -/
theorem chainModel_tracial_propagator_susceptibility (n : ℕ) (z : ℂ) :
    ((chainModel (n + 1)).tracial
      (star ((chainModel (n + 1)).fwdPropagator z) *
        (chainModel (n + 1)).fwdPropagator z)).re =
    ∑ k ∈ Finset.range (n + 1),
      (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) * (‖z‖ ^ 2) ^ k := by
  let G : FinOp (n + 1) := (chainModel (n + 1)).fwdPropagator z
  have htr_eq : (chainModel (n + 1)).tracial
      (star ((chainModel (n + 1)).fwdPropagator z) * (chainModel (n + 1)).fwdPropagator z) =
      finOpTracePosMap (n + 1) (star G * G) :=
    chainModel_tracial_eq (n + 1) (star G * G)
  rw [htr_eq]
  have hG_sum : G = ∑ k ∈ Finset.range (n + 1), z ^ k • chainOp (n + 1) ^ k := by
    have hd : (chainModel (n + 1)).fwd ^ (n + 1) = 0 := chainOp_pow_eq_zero (n + 1)
    exact (chainModel (n + 1)).fwdPropagator_eq_sum_of_pow_eq_zero hd z
  have hdiag : ∀ i : Fin (n + 1),
      ⟪stdBasis (n + 1) i, (star G * G) (stdBasis (n + 1) i)⟫_ℂ =
      ∑ k ∈ Finset.range (n + 1),
        (((‖z‖ ^ 2) ^ k : ℝ) : ℂ) * (if k ≤ i.val then 1 else 0) := by
    intro i
    have hadj : ⟪stdBasis (n + 1) i, (star G * G) (stdBasis (n + 1) i)⟫_ℂ =
        ⟪G (stdBasis (n + 1) i), G (stdBasis (n + 1) i)⟫_ℂ := by
      change ⟪stdBasis (n + 1) i, (ContinuousLinearMap.adjoint G) (G (stdBasis (n + 1) i))⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [hadj, hG_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sum_inner, Finset.sum_eq_single j]
    · simp only [smul_apply, inner_smul_left, inner_smul_right,
        inner_chainOp_pow_stdBasis, true_and]
      have hnorm : z ^ j * (starRingEnd ℂ) (z ^ j) = (((‖z‖ ^ 2) ^ j : ℝ) : ℂ) := by
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_pow,
          ← pow_mul, mul_comm j 2, pow_mul]
      rw [← mul_assoc, hnorm]
    · intro k _ hkj
      simp only [smul_apply, inner_smul_left, inner_smul_right, inner_chainOp_pow_stdBasis]
      rw [ite_eq_right (fun h ↦ hkj h.1), mul_zero, mul_zero]
    · intro hmem; exact absurd hj hmem
  change (((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i : Fin (n + 1), ⟪stdBasis (n + 1) i, (star G * G) (stdBasis (n + 1) i)⟫_ℂ).re = _
  simp only [hdiag]
  rw [Finset.sum_comm, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
  rw [← Finset.mul_sum]
  have hcnt : (∑ i : Fin (n + 1), (if k ≤ i.val then (1 : ℂ) else 0)) =
      (((n + 1 - k : ℕ) : ℝ) : ℂ) := by
    rw [← Finset.sum_filter, Finset.sum_const, card_fin_le_val (n + 1) k hle, nsmul_eq_mul,
      mul_one, Complex.ofReal_natCast]
  rw [hcnt, ← mul_assoc]
  have hreal : (((n + 1 : ℕ) : ℂ)⁻¹ * (((‖z‖ ^ 2) ^ k : ℝ) : ℂ) *
      (((n + 1 - k : ℕ) : ℝ) : ℂ)).re =
      (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) * (‖z‖ ^ 2) ^ k := by
    have hn_pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, Nat.cast_sub hle]
    push_cast
    field_simp
  exact hreal

/-- At the critical coupling `z = 1`, the massless 1D chain propagator susceptibility equals
`(n + 2) / 2` and diverges to `+∞` as causal depth `n → ∞`. -/
theorem chainModel_propagatorGram_critical_divergence :
    (∀ n : ℕ, ((chainModel (n + 1)).tracial (chainModel (n + 1)).propagatorGram).re =
      ((n + 2 : ℝ) / 2)) ∧
    Tendsto (fun n : ℕ ↦ ((chainModel (n + 1)).tracial (chainModel (n + 1)).propagatorGram).re)
      atTop atTop := by
  have hval : ∀ n : ℕ, ((chainModel (n + 1)).tracial (chainModel (n + 1)).propagatorGram).re =
      ((n + 2 : ℝ) / 2) := by
    intro n
    have htr : (chainModel (n + 1)).tracial (chainModel (n + 1)).propagatorGram =
        (chainModel (n + 1)).tracial
          (star ((chainModel (n + 1)).fwdPropagator 1) * (chainModel (n + 1)).fwdPropagator 1) :=
      (chainModel (n + 1)).tracial_mul_comm _ _
    rw [htr, chainModel_tracial_propagator_susceptibility n 1]
    simp only [norm_one, one_pow, mul_one]
    have hsum_id : ∀ m : ℕ, (2 : ℝ) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) =
        (m : ℝ) * ((m : ℝ) + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
        ring
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hsplit : ∑ k ∈ Finset.range (n + 1), (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        ((n + 1 : ℕ) : ℝ) - (∑ k ∈ Finset.range (n + 1), (k : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.sum_div]
    rw [hsplit]
    have hid := hsum_id n
    push_cast at hn_ne ⊢
    field_simp
    linarith
  refine ⟨hval, ?_⟩
  simp only [hval]
  exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private theorem weighted_geom_sum_identity (r : ℝ) :
    ∀ N : ℕ, (1 - r) * (∑ k ∈ Finset.range (N + 1), (k : ℝ) * r ^ k) + (N : ℝ) * r ^ (N + 1) =
      r * ∑ j ∈ Finset.range N, r ^ j
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ (fun k ↦ (k : ℝ) * r ^ k) (N + 1),
      Finset.sum_range_succ (fun j ↦ r ^ j) N]
    have ih := weighted_geom_sum_identity r N
    push_cast
    rw [pow_succ r (N + 1), pow_succ r N]
    linear_combination ih

/-- For every subcritical coupling `‖z‖ < 1`, the `chainModel (n + 1)` 2-point propagator
susceptibility converges to `(1 - ‖z‖ ^ 2)⁻¹` as `n → ∞`. -/
theorem chainModel_propagator_susceptibility_tendsto {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ ↦
      ((chainModel (n + 1)).tracial
        (star ((chainModel (n + 1)).fwdPropagator z) *
          (chainModel (n + 1)).fwdPropagator z)).re)
      atTop (nhds ((1 - ‖z‖ ^ 2)⁻¹)) := by
  let r : ℝ := ‖z‖ ^ 2
  have hr0 : 0 ≤ r := sq_nonneg ‖z‖
  have hr1 : r < 1 := by
    dsimp only [r]
    nlinarith [norm_nonneg z]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom_sum : ∀ m : ℕ, (1 - r) * ∑ j ∈ Finset.range m, r ^ j = 1 - r ^ m := by
    intro m
    have h := mul_neg_geom_sum r m
    linarith
  have htail_le : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * r ^ k) ≤ (1 - r)⁻¹ ^ 2 := by
    intro n
    have hid := weighted_geom_sum_identity r n
    have hnn : 0 ≤ (n : ℝ) * r ^ (n + 1) := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 _)
    have h1 : (1 - r) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * r ^ k) ≤
        r * ∑ j ∈ Finset.range n, r ^ j := by linarith
    have h2 : (1 - r) * (r * ∑ j ∈ Finset.range n, r ^ j) ≤ 1 := by
      have hg := hgeom_sum n
      have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
      have hr_le1 : r ≤ 1 := hr1.le
      nlinarith [mul_nonneg hr0 (Finset.sum_nonneg fun j (_ : j ∈ Finset.range n) ↦
        pow_nonneg hr0 j)]
    have h3 : (1 - r) ^ 2 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * r ^ k) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left h1 h1mr.le
      nlinarith
    have hsq_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1mr
    have hmul := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hsq_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul, mul_one, ← inv_pow] at hmul
  have hsplit : ∀ n : ℕ,
      ((chainModel (n + 1)).tracial
        (star ((chainModel (n + 1)).fwdPropagator z) *
          (chainModel (n + 1)).fwdPropagator z)).re =
      (1 - r ^ (n + 1)) * (1 - r)⁻¹ -
        (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * r ^ k := by
    intro n
    rw [chainModel_tracial_propagator_susceptibility n z]
    have hterm : ∀ k : ℕ,
        (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) * r ^ k =
          r ^ k - (((n + 1 : ℕ) : ℝ)⁻¹) * ((k : ℝ) * r ^ k) := fun k ↦ by ring
    simp_rw [show ‖z‖ ^ 2 = r from rfl, hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    have hg := hgeom_sum (n + 1)
    calc
      ∑ j ∈ Finset.range (n + 1), r ^ j
        = ((1 - r) * ∑ j ∈ Finset.range (n + 1), r ^ j) * (1 - r)⁻¹ := by
            rw [mul_right_comm, mul_inv_cancel₀ h1mr.ne', one_mul]
      _ = (1 - r ^ (n + 1)) * (1 - r)⁻¹ := by rw [hg]
  simp_rw [hsplit]
  have hpow0 : Tendsto (fun n : ℕ ↦ r ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
  have hmain : Tendsto (fun n : ℕ ↦ (1 - r ^ (n + 1)) * (1 - r)⁻¹) atTop (nhds ((1 - r)⁻¹)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).mul_const (1 - r)⁻¹
    simpa using h1
  have herr : Tendsto
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * r ^ k)
      atTop (nhds 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹) * (1 - r)⁻¹ ^ 2)
      (fun n ↦ ?_) (fun n ↦ ?_) ?_
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr0 k))
    · exact mul_le_mul_of_nonneg_left (htail_le n) (inv_nonneg.mpr (Nat.cast_nonneg _))
    · have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
      simpa using hinv.mul_const (((1 - r) ^ 2)⁻¹)
  simpa [r] using hmain.sub herr

/-- A branching rate `B.branchingRate m` at an active step `0 < m < B.causalDepth` bounds the
2-point propagator susceptibility on the disk
`‖z‖ * ‖B.fwd‖ < Real.exp (B.branchingRate m / (2 * m))` independently of causal depth. -/
theorem tracial_propagator_susceptibility_le_of_branchingRate
    {m : ℕ} (hm : 0 < m) (hmd : m < B.causalDepth) {z : ℂ}
    (hz : ‖z‖ * ‖B.fwd‖ < Real.exp (B.branchingRate m / (2 * (m : ℝ)))) :
    (B.tracial (star (B.fwdPropagator z) * B.fwdPropagator z)).re ≤
      ((∑ r ∈ Finset.range m, (‖z‖ * ‖B.fwd‖) ^ r) *
        (1 - (‖z‖ * ‖B.fwd‖) ^ m * Real.exp (-B.branchingRate m / 2))⁻¹) ^ 2 := by
  calc
    (B.tracial (star (B.fwdPropagator z) * B.fwdPropagator z)).re
      = B.purity (B.fwdPropagator z) := rfl
    _ ≤ ‖B.fwdPropagator z‖ ^ 2 := B.purity_le_norm_sq (B.fwdPropagator z)
    _ ≤ ((∑ r ∈ Finset.range m, (‖z‖ * ‖B.fwd‖) ^ r) *
          (1 - (‖z‖ * ‖B.fwd‖) ^ m * Real.exp (-B.branchingRate m / 2))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (B.norm_fwdPropagator_le_of_branchingRate hm hmd hz) 2

/-- Any strictly positive branching rate `0 < B.branchingRate m` at an active step `0 < m` bounds
the 2-point propagator susceptibility at the critical coupling `‖z‖ * ‖B.fwd‖ = 1` independently of
causal depth. -/
theorem tracial_propagator_susceptibility_critical_le_of_branchingRate_pos
    {m : ℕ} (hm : 0 < m) (hmd : m < B.causalDepth)
    (hpos : 0 < B.branchingRate m) {z : ℂ} (hz : ‖z‖ * ‖B.fwd‖ = 1) :
    (B.tracial (star (B.fwdPropagator z) * B.fwdPropagator z)).re ≤
      ((m : ℝ) * (1 - Real.exp (-B.branchingRate m / 2))⁻¹) ^ 2 := by
  calc
    (B.tracial (star (B.fwdPropagator z) * B.fwdPropagator z)).re
      = B.purity (B.fwdPropagator z) := rfl
    _ ≤ ‖B.fwdPropagator z‖ ^ 2 := B.purity_le_norm_sq (B.fwdPropagator z)
    _ ≤ ((m : ℝ) * (1 - Real.exp (-B.branchingRate m / 2))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (B.norm_fwdPropagator_critical_le_of_branchingRate_pos hm hmd hpos hz) 2

omit B in
/-- Along any sequence of bounded systems with diverging causal depth and Fekete branching density
`ρ`, the 2-point propagator susceptibility stays eventually uniformly bounded on every disk
`‖z‖ < Real.exp (ρ / 2)`. -/
theorem exists_eventually_susceptibility_le_of_fekete (S : ℕ → BoundedSystem.{u})
    {β : ℕ → ℝ} {ρ : ℝ}
    (hdepth : Tendsto (fun n ↦ (S n).causalDepth) atTop atTop)
    (hβ : ∀ k, Tendsto (fun n ↦ (S n).branchingRate k) atTop (nhds (β k)))
    (hρ : Tendsto (fun k : ℕ ↦ β k / (k : ℝ)) atTop (nhds ρ))
    {z : ℂ} (hz : ‖z‖ < Real.exp (ρ / 2)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      ((S n).tracial (star ((S n).normFwdPropagator z) * (S n).normFwdPropagator z)).re ≤ C := by
  rcases exists_eventually_norm_fwdPropagator_le_of_fekete S hdepth hβ hρ hz with ⟨M, hM⟩
  refine ⟨M ^ 2, ?_⟩
  filter_upwards [hM] with n hn
  calc
    ((S n).tracial (star ((S n).normFwdPropagator z) * (S n).normFwdPropagator z)).re
      = (S n).purity ((S n).normFwdPropagator z) := rfl
    _ ≤ ‖(S n).normFwdPropagator z‖ ^ 2 := (S n).purity_le_norm_sq _
    _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2

omit B in
/-- Whenever the continuum Fekete branching density `ρ` is strictly positive, the 2-point propagator
susceptibility stays eventually uniformly bounded at the critical coupling `‖z‖ = 1` where
`chainModel` diverges. -/
theorem exists_eventually_critical_susceptibility_le_of_fekete_pos (S : ℕ → BoundedSystem.{u})
    {β : ℕ → ℝ} {ρ : ℝ}
    (hdepth : Tendsto (fun n ↦ (S n).causalDepth) atTop atTop)
    (hβ : ∀ k, Tendsto (fun n ↦ (S n).branchingRate k) atTop (nhds (β k)))
    (hρ : Tendsto (fun k : ℕ ↦ β k / (k : ℝ)) atTop (nhds ρ))
    (hρ_pos : 0 < ρ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      ((S n).tracial (star ((S n).normFwdPropagator z) * (S n).normFwdPropagator z)).re ≤ C :=
  exists_eventually_susceptibility_le_of_fekete S hdepth hβ hρ
    (by rw [hz]; exact Real.one_lt_exp_iff.mpr (by linarith))

end BoundedSystem
