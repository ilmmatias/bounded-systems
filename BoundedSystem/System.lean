module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
This module defines `BoundedSystem` from Axioms 1–5:

- `Alg`: the unital C⋆-algebra of internal observables (Axiom 1), nontrivial so that `1 ≠ 0`
  distinguishes a bounded system from the null system (Axiom 2).
- `flipAut` (`T`), `signAut` (`C`), and `uniform_scale`: two involutive `*-automorphisms` of `Alg`
  generating the Klein four-group `ℤ₂ × ℤ₂` (`flipAut fwd = bwd`, `signAut fwd = -fwd`), proved to
  commute on all of `Alg` from `generated`, together with a uniform lower scale on non-vanishing
  powers of `fwd` ruling out decaying weights that would distinguish nodes (Axiom 3).
- `fwd`: the internal directed communication generator, with `StarAlgebra.elemental ℂ fwd = ⊤`
  (Axiom 4) and `1 - z • fwd` invertible for every `z : ℂ` (Axiom 5).
- Nilpotency and non-commutativity: `B.isNilpotent_fwd`, minimal `B.causalDepth`, and
  `Commute B.symGen B.fluxGen ↔ B.fwd = 0`.
- `BoundedSystem.trivial` (`Alg = ℂ`, `fwd = 0`) witnesses consistency of the axioms.
-/

@[expose] public section

open scoped ComplexOrder

universe u

/-- A bounded system formalized from Axioms 1–5 without external node labels or source/target
maps. -/
structure BoundedSystem : Type (u + 1) where
  /-- The closed unital C⋆-algebra of all internal observables (Axiom 1). -/
  Alg : Type u
  /-- C⋆-algebra structure on `Alg` (Axiom 1). -/
  [cstar : CStarAlgebra Alg]
  /-- Spectral partial order on `Alg`. -/
  [partialOrder : PartialOrder Alg]
  /-- Star-ordered ring structure on `Alg`. -/
  [starOrdered : StarOrderedRing Alg]
  /-- Non-triviality distinguishing a bounded system from the null system (Axiom 2). -/
  [nontrivial : Nontrivial Alg]
  /-- Internal directed communication generator (Axiom 4). -/
  fwd : Alg
  /-- Internal `ℤ₂` causal-reversal automorphism `T : fwd ↦ star fwd` (Axiom 3). -/
  flipAut : Alg ≃⋆ₐ[ℂ] Alg
  /-- Involution law for `flipAut`. -/
  flipAut_involutive : ∀ x, flipAut (flipAut x) = x
  /-- Action of `flipAut` swapping forward and backward directed communication. -/
  flipAut_fwd : flipAut fwd = star fwd
  /-- Internal `ℤ₂` charge/parity sign-flip automorphism `C : fwd ↦ -fwd` (Axiom 3). -/
  signAut : Alg ≃⋆ₐ[ℂ] Alg
  /-- Involution law for `signAut`. -/
  signAut_involutive : ∀ x, signAut (signAut x) = x
  /-- Action of `signAut` negating directed communication. -/
  signAut_fwd : signAut fwd = -fwd
  /-- Uniform interaction scale (Axiom 3): non-vanishing powers of `fwd` admit a positive
  exponential lower bound, ruling out decaying edge weights that would distinguish nodes. -/
  uniform_scale : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, fwd ^ k ≠ 0 → c ^ k ≤ ‖fwd ^ k‖
  /-- `Alg` is internally generated as a unital C⋆-algebra by `fwd` (Axioms 1 and 4). -/
  generated : StarAlgebra.elemental ℂ fwd = ⊤
  /-- Acyclicity: `1 - z • fwd` is invertible for every complex coupling `z` (Axiom 5). -/
  acyclic : ∀ z : ℂ, IsUnit (1 - z • fwd)

attribute [instance] BoundedSystem.cstar BoundedSystem.partialOrder
  BoundedSystem.starOrdered BoundedSystem.nontrivial

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Backward directed communication generator `bwd = star fwd`. -/
def bwd : B.Alg :=
  star B.fwd

/-- Symmetrized link generator `H_sym = fwd + bwd`. -/
def symGen : B.Alg :=
  B.fwd + B.bwd

/-- Signed-flux generator `H_flux = i • (fwd - bwd)`. -/
def fluxGen : B.Alg :=
  Complex.I • (B.fwd - B.bwd)

@[simp]
theorem star_fwd : star B.fwd = B.bwd :=
  rfl

@[simp]
theorem star_bwd : star B.bwd = B.fwd :=
  star_star B.fwd

@[simp]
theorem star_symGen : star B.symGen = B.symGen := by
  rw [symGen, star_add, star_fwd, star_bwd, add_comm]

@[simp]
theorem star_fluxGen : star B.fluxGen = B.fluxGen := by
  rw [fluxGen, star_smul, star_sub, star_fwd, star_bwd, Complex.star_def, Complex.conj_I,
    neg_smul, ← smul_neg, neg_sub]

theorem isSelfAdjoint_symGen : IsSelfAdjoint B.symGen :=
  B.star_symGen

theorem isSelfAdjoint_fluxGen : IsSelfAdjoint B.fluxGen :=
  B.star_fluxGen

@[simp]
theorem flipAut_flipAut (x : B.Alg) : B.flipAut (B.flipAut x) = x :=
  B.flipAut_involutive x

@[simp]
theorem flipAut_bwd : B.flipAut B.bwd = B.fwd := by
  rw [bwd, ← B.flipAut_fwd, B.flipAut_flipAut]

@[simp]
theorem flipAut_symGen : B.flipAut B.symGen = B.symGen := by
  rw [symGen, map_add, B.flipAut_fwd, B.flipAut_bwd, add_comm, star_fwd]

@[simp]
theorem flipAut_fluxGen : B.flipAut B.fluxGen = -B.fluxGen := by
  rw [fluxGen, map_smul, map_sub, B.flipAut_fwd, B.flipAut_bwd, ← smul_neg, neg_sub, star_fwd]

@[simp]
theorem signAut_signAut (x : B.Alg) : B.signAut (B.signAut x) = x :=
  B.signAut_involutive x

@[simp]
theorem signAut_bwd : B.signAut B.bwd = -B.bwd := by
  rw [bwd, map_star, B.signAut_fwd, star_neg]

@[simp]
theorem signAut_symGen : B.signAut B.symGen = -B.symGen := by
  rw [symGen, map_add, B.signAut_fwd, B.signAut_bwd, neg_add]

@[simp]
theorem signAut_fluxGen : B.signAut B.fluxGen = -B.fluxGen := by
  rw [fluxGen, map_smul, map_sub, B.signAut_fwd, B.signAut_bwd, ← smul_neg]
  congr 1
  abel

theorem flipAut_isometry : Isometry B.flipAut :=
  StarAlgEquiv.isometry B.flipAut

theorem flipAut_norm (x : B.Alg) : ‖B.flipAut x‖ = ‖x‖ :=
  StarAlgEquiv.norm_map B.flipAut x

theorem flipAut_continuous : Continuous B.flipAut :=
  B.flipAut_isometry.continuous

theorem signAut_isometry : Isometry B.signAut :=
  StarAlgEquiv.isometry B.signAut

theorem signAut_norm (x : B.Alg) : ‖B.signAut x‖ = ‖x‖ :=
  StarAlgEquiv.norm_map B.signAut x

theorem signAut_continuous : Continuous B.signAut :=
  B.signAut_isometry.continuous

/-- Klein four-group commutativity `T ∘ C = C ∘ T` on all of `B.Alg`, derived from `B.generated`
and continuity of `flipAut` and `signAut`. -/
theorem flipAut_signAut_comm (x : B.Alg) :
    B.flipAut (B.signAut x) = B.signAut (B.flipAut x) := by
  let S : StarSubalgebra ℂ B.Alg :=
    { carrier := { y : B.Alg | B.flipAut (B.signAut y) = B.signAut (B.flipAut y) }
      mul_mem' := fun {a b} ha hb ↦ by
        change B.flipAut (B.signAut (a * b)) = B.signAut (B.flipAut (a * b))
        simp only [map_mul]
        rw [ha, hb]
      one_mem' := by
        change B.flipAut (B.signAut 1) = B.signAut (B.flipAut 1)
        simp only [map_one]
      add_mem' := fun {a b} ha hb ↦ by
        change B.flipAut (B.signAut (a + b)) = B.signAut (B.flipAut (a + b))
        simp only [map_add]
        rw [ha, hb]
      zero_mem' := by
        change B.flipAut (B.signAut 0) = B.signAut (B.flipAut 0)
        simp only [map_zero]
      algebraMap_mem' := fun c ↦ by
        change B.flipAut (B.signAut (algebraMap ℂ B.Alg c)) =
          B.signAut (B.flipAut (algebraMap ℂ B.Alg c))
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      star_mem' := fun {a} ha ↦ by
        change B.flipAut (B.signAut (star a)) = B.signAut (B.flipAut (star a))
        simp only [map_star]
        rw [ha] }
  have hfwd : B.fwd ∈ S := by
    change B.flipAut (B.signAut B.fwd) = B.signAut (B.flipAut B.fwd)
    rw [B.signAut_fwd, map_neg, B.flipAut_fwd, star_fwd, B.signAut_bwd]
  have hle_adjoin : StarAlgebra.adjoin ℂ ({B.fwd} : Set B.Alg) ≤ S := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hfwd
  have hclosed : IsClosed (S : Set B.Alg) :=
    isClosed_eq (B.flipAut_continuous.comp B.signAut_continuous)
      (B.signAut_continuous.comp B.flipAut_continuous)
  have hle_elem : StarAlgebra.elemental ℂ B.fwd ≤ S :=
    StarSubalgebra.topologicalClosure_minimal hle_adjoin hclosed
  have hx : x ∈ S := by
    have hmem : x ∈ StarAlgebra.elemental ℂ B.fwd := by
      rw [B.generated]
      trivial
    exact hle_elem hmem
  exact hx

theorem flipAut_signAut_fluxGen : B.flipAut (B.signAut B.fluxGen) = B.fluxGen := by
  rw [B.signAut_fluxGen, map_neg, B.flipAut_fluxGen, neg_neg]

theorem flipAut_signAut_symGen : B.flipAut (B.signAut B.symGen) = -B.symGen := by
  rw [B.signAut_symGen, map_neg, B.flipAut_symGen]

theorem fwd_eq : B.fwd = ((2 : ℂ)⁻¹) • (B.symGen - Complex.I • B.fluxGen) := by
  rw [symGen, fluxGen, smul_smul]
  have hc : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [hc, neg_one_smul, sub_neg_eq_add]
  have h : (B.fwd + B.bwd) + (B.fwd - B.bwd) = (2 : ℂ) • B.fwd := by
    rw [two_smul]
    abel
  rw [h, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

theorem bwd_eq : B.bwd = ((2 : ℂ)⁻¹) • (B.symGen + Complex.I • B.fluxGen) := by
  rw [← B.star_fwd, B.fwd_eq, star_smul, star_sub, star_smul, B.star_symGen, B.star_fluxGen]
  simp [sub_eq_add_neg]

private def scalarStarSubalgebra : StarSubalgebra ℂ B.Alg where
  carrier := Set.range (fun c : ℂ ↦ c • (1 : B.Alg))
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ * c₂, by rw [smul_mul_smul_comm, mul_one]⟩
  one_mem' := ⟨1, one_smul ℂ 1⟩
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, add_smul c₁ c₂ 1⟩
  zero_mem' := ⟨0, zero_smul ℂ 1⟩
  algebraMap_mem' c := ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
  star_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨star c, by rw [star_smul, star_one]⟩

/-- When `B.fwd = 0`, every internal observable in `B.Alg` is a scalar multiple of `1`. -/
theorem exists_smul_one_of_fwd_eq_zero (hf : B.fwd = 0) (x : B.Alg) :
    ∃ c : ℂ, x = c • (1 : B.Alg) := by
  have hle_adjoin : StarAlgebra.adjoin ℂ ({B.fwd} : Set B.Alg) ≤ B.scalarStarSubalgebra := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff, hf]
    exact B.scalarStarSubalgebra.zero_mem
  have hsub_eq : B.scalarStarSubalgebra.toSubalgebra.toSubmodule =
      LinearMap.range (LinearMap.toSpanSingleton ℂ B.Alg (1 : B.Alg)) := by
    ext y
    simp [LinearMap.mem_range]
    rfl
  have hfin : FiniteDimensional ℂ B.scalarStarSubalgebra.toSubalgebra.toSubmodule := by
    rw [hsub_eq]
    exact Module.Finite.range _
  have hclosed : IsClosed (B.scalarStarSubalgebra : Set B.Alg) :=
    Submodule.isClosed_of_finiteDimensional B.scalarStarSubalgebra.toSubalgebra.toSubmodule
  have hle_elem : StarAlgebra.elemental ℂ B.fwd ≤ B.scalarStarSubalgebra :=
    StarSubalgebra.topologicalClosure_minimal hle_adjoin hclosed
  have hx : x ∈ B.scalarStarSubalgebra := by
    have hmem : x ∈ StarAlgebra.elemental ℂ B.fwd := by
      rw [B.generated]
      trivial
    exact hle_elem hmem
  rcases hx with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- Axiom 5 implies `spectrum ℂ B.fwd ⊆ {0}` (quasinilpotency). -/
theorem spectrum_fwd_subset_zero : spectrum ℂ B.fwd ⊆ ({0} : Set ℂ) := by
  intro μ hμ
  rw [Set.mem_singleton_iff]
  by_contra hne
  rw [spectrum.mem_iff] at hμ
  apply hμ
  have hfac : algebraMap ℂ B.Alg μ - B.fwd = μ • (1 - μ⁻¹ • B.fwd) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [hfac, Algebra.smul_def]
  exact ((IsUnit.mk0 μ hne).map (algebraMap ℂ B.Alg)).mul (B.acyclic μ⁻¹)

/-- Spectral radius of `B.fwd` vanishes (quasinilpotency from Axiom 5). -/
theorem spectralRadius_fwd_eq_zero : spectralRadius ℂ B.fwd = 0 := by
  rw [spectralRadius_eq_of_unital, ← bot_eq_zero, iSup₂_eq_bot]
  intro μ hμ
  have h0 : μ = 0 := B.spectrum_fwd_subset_zero hμ
  simp [h0]

/-- Axiom 3&5 then implies `B.fwd` is fully nilpotent (`∃ d : ℕ, B.fwd ^ d = 0`). -/
theorem isNilpotent_fwd : IsNilpotent B.fwd := by
  by_contra hnot
  have hne : ∀ k : ℕ, B.fwd ^ k ≠ 0 := fun k hk ↦ hnot ⟨k, hk⟩
  rcases B.uniform_scale with ⟨c, hc_pos, hscale⟩
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B.fwd
  rw [B.spectralRadius_fwd_eq_zero] at htend
  have hev := htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hc_pos))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  let n : ℕ := max N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  have hle : c ≤ ‖B.fwd ^ n‖ ^ (1 / (n : ℝ)) := by
    have hpow : (c ^ n) ^ (1 / (n : ℝ)) ≤ ‖B.fwd ^ n‖ ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hc_pos.le n) (hscale n (hne n))
        (div_nonneg zero_le_one (Nat.cast_nonneg n))
    have hcn : (c ^ n) ^ (1 / (n : ℝ)) = c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hn_pos.ne',
        Real.rpow_one]
    rwa [hcn] at hpow
  exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) (hN n (le_max_left N 1))

/-- Full nilpotency of `B.bwd`: `B.bwd` is nilpotent with the same index as `B.fwd`. -/
theorem isNilpotent_bwd : IsNilpotent B.bwd := by
  rcases B.isNilpotent_fwd with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  rw [bwd, ← star_pow, hd, star_zero]

/-- Minimal causal depth `d : ℕ` such that `B.fwd ^ d = 0`. -/
noncomputable def causalDepth : ℕ :=
  @Nat.find (fun d ↦ B.fwd ^ d = 0) (Classical.decPred _) B.isNilpotent_fwd

/-- Nilpotency at `B.causalDepth`: `B.fwd ^ B.causalDepth = 0`. -/
theorem fwd_pow_causalDepth : B.fwd ^ B.causalDepth = 0 :=
  @Nat.find_spec (fun d ↦ B.fwd ^ d = 0) (Classical.decPred _) B.isNilpotent_fwd

/-- Minimality of `B.causalDepth`: `B.fwd ^ k ≠ 0` for every `k < B.causalDepth`. -/
theorem fwd_pow_ne_zero_of_lt_causalDepth {k : ℕ} (hk : k < B.causalDepth) :
    B.fwd ^ k ≠ 0 :=
  @Nat.find_min (fun d ↦ B.fwd ^ d = 0) (Classical.decPred _) B.isNilpotent_fwd k hk

/-- `B.bwd` also vanishes at `B.causalDepth`. -/
theorem bwd_pow_causalDepth : B.bwd ^ B.causalDepth = 0 := by
  rw [bwd, ← star_pow, B.fwd_pow_causalDepth, star_zero]

/-- `1 ≤ B.causalDepth` since `B.Alg` is nontrivial (`1 ≠ 0`). -/
theorem one_le_causalDepth : 1 ≤ B.causalDepth := by
  by_contra h
  have h0 : B.causalDepth = 0 := by omega
  have h1 : (1 : B.Alg) = 0 := by
    simpa [h0] using B.fwd_pow_causalDepth
  exact one_ne_zero h1

/-- `B.causalDepth = 1` if and only if `B.fwd = 0`. -/
theorem causalDepth_eq_one_iff_fwd_eq_zero : B.causalDepth = 1 ↔ B.fwd = 0 := by
  constructor
  · intro h
    have h1 := B.fwd_pow_causalDepth
    rw [h, pow_one] at h1
    exact h1
  · intro hf
    have hle : B.causalDepth ≤ 1 :=
      @Nat.find_min' (fun d ↦ B.fwd ^ d = 0) (Classical.decPred _) B.isNilpotent_fwd 1
        (by rw [pow_one, hf])
    exact le_antisymm hle B.one_le_causalDepth

/-- In any C⋆-algebra, a normal element with entire resolvent (`∀ z, IsUnit (1 - z • x)`) is
necessarily zero. -/
theorem eq_zero_of_commute_star_of_entire_resolvent {A : Type*} [CStarAlgebra A]
    {x : A} (hcomm : Commute (star x) x) (hres : ∀ z : ℂ, IsUnit (1 - z • x)) : x = 0 := by
  have hspec : spectrum ℂ x ⊆ ({0} : Set ℂ) := by
    intro μ hμ
    rw [Set.mem_singleton_iff]
    by_contra hne
    rw [spectrum.mem_iff] at hμ
    apply hμ
    have hfac : algebraMap ℂ A μ - x = μ • (1 - μ⁻¹ • x) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [hfac, Algebra.smul_def]
    exact ((IsUnit.mk0 μ hne).map (algebraMap ℂ A)).mul (hres μ⁻¹)
  have _ : IsStarNormal x := ⟨hcomm⟩
  have hrad : spectralRadius ℂ x = 0 := by
    rw [spectralRadius_eq_of_unital, ← bot_eq_zero, iSup₂_eq_bot]
    intro μ hμ
    have h0 : μ = 0 := hspec hμ
    simp [h0]
  have hnorm : (‖x‖₊ : ENNReal) = 0 := by
    rw [← IsStarNormal.spectralRadius_eq_nnNorm x, hrad]
  exact nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp hnorm)

/-- `bwd` and `fwd` commute if and only if `B.fwd = 0`. -/
theorem commute_bwd_fwd_iff_fwd_eq_zero : Commute B.bwd B.fwd ↔ B.fwd = 0 := by
  constructor
  · intro hcomm
    exact eq_zero_of_commute_star_of_entire_resolvent hcomm B.acyclic
  · intro hf
    rw [hf]
    exact Commute.zero_right _

/-- `H_sym` and `H_flux` commute if and only if `B.fwd = 0`. -/
theorem commute_symGen_fluxGen_iff_fwd_eq_zero : Commute B.symGen B.fluxGen ↔ B.fwd = 0 := by
  constructor
  · intro hcomm
    have hbf : Commute B.bwd B.fwd := by
      rw [B.bwd_eq, B.fwd_eq]
      refine ((Commute.refl B.symGen).sub_right (hcomm.smul_right Complex.I)).add_left
        ((hcomm.symm.smul_left Complex.I).sub_right
          ((Commute.refl B.fluxGen).smul_left Complex.I |>.smul_right Complex.I))
        |>.smul_left ((2 : ℂ)⁻¹) |>.smul_right ((2 : ℂ)⁻¹)
    exact B.commute_bwd_fwd_iff_fwd_eq_zero.mp hbf
  · intro hf
    have hb : B.bwd = 0 := by rw [bwd, hf, star_zero]
    have hs : B.symGen = 0 := by rw [symGen, hf, hb, add_zero]
    rw [hs]
    exact Commute.zero_left _

theorem not_commute_symGen_fluxGen_of_fwd_ne_zero (hne : B.fwd ≠ 0) :
    ¬ Commute B.symGen B.fluxGen := by
  intro h
  exact hne (B.commute_symGen_fluxGen_iff_fwd_eq_zero.mp h)

/-- Canonical communication-free bounded system (`Alg = ℂ`, `fwd = 0`), witnessing consistency of
Axioms 1–5. -/
noncomputable def trivial : BoundedSystem.{0} where
  Alg := ℂ
  cstar := inferInstance
  partialOrder := inferInstance
  starOrdered := inferInstance
  nontrivial := inferInstance
  fwd := 0
  flipAut := StarAlgEquiv.refl ℂ ℂ
  flipAut_involutive _ := rfl
  flipAut_fwd := by simp
  signAut := StarAlgEquiv.refl ℂ ℂ
  signAut_involutive _ := rfl
  signAut_fwd := by simp
  uniform_scale := ⟨1, zero_lt_one, fun k hk ↦ by
    cases k with
    | zero => simp
    | succ k => exact absurd (zero_pow (Nat.succ_ne_zero k)) hk⟩
  generated := by
    apply top_unique
    intro c _
    have h1 : (1 : ℂ) ∈ StarAlgebra.elemental ℂ (0 : ℂ) :=
      (StarAlgebra.elemental ℂ (0 : ℂ)).one_mem
    have hc := (StarAlgebra.elemental ℂ (0 : ℂ)).smul_mem h1 c
    simpa using hc
  acyclic z := by
    simp

end BoundedSystem
