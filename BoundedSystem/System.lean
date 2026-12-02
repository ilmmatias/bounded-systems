module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
This module defines the `BoundedSystem` structure directly from Axioms 1 to 5 and proves its
foundational algebraic consequences:

- The unital C⋆-algebra of internal observables `Alg`, nontrivial so `1 ≠ 0` (Axioms 1 and 2).
- The directed communication generator `fwd` generating `Alg` (`StarAlgebra.elemental ℂ fwd = ⊤`),
  its adjoint `bwd = star fwd`, and the internal self-adjoint generators `symGen` and `fluxGen`
  (Axioms 3 and 4).
- Causal-reversal symmetry `flipAut`, sign-flip symmetry `signAut`, uniform bond strength
  (`uniform_scale` and `power_scaled_partial_isometry`), trivial center, and acyclicity via an
  entire resolvent `∀ z : ℂ, IsUnit (1 - z • fwd)` (Axioms 3 and 5).
- Nilpotency of `fwd` with intrinsic `causalDepth`, finite-dimensionality
  (`FiniteDimensional ℂ B.Alg`), internal commutativity and quadratic-commutator characterizations
  of depths 1&2, impossibility of direct-product decomposition (`IsEmpty (B.Alg ≃⋆ₐ[ℂ] A₁ × A₂)`),
  and properness of the `signAut`-fixed and `flipAut`-fixed subalgebras equivalent to
  non-commutativity of `B.Alg`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

/-- A bounded system formalized from Axioms 1–5. -/
structure BoundedSystem : Type (u + 1) where
  /-- The closed unital C⋆-algebra of all internal observables (Axiom 1). -/
  Alg : Type u
  /-- C⋆-algebra structure on `Alg`. -/
  [cstar : CStarAlgebra Alg]
  /-- Spectral partial order on `Alg`. -/
  [partialOrder : PartialOrder Alg]
  /-- Star-ordered ring structure on `Alg`. -/
  [starOrdered : StarOrderedRing Alg]
  /-- Non-triviality distinguishing a bounded system from the null system (Axiom 2). -/
  [nontrivial : Nontrivial Alg]
  /-- Internal directed communication generator (Axiom 4). -/
  fwd : Alg
  /-- Internal `ℤ₂` edge-reversal automorphism `T : fwd ↦ star fwd` (Axiom 3, rules out intrinsic
  handedness between forward and backward directions so edge orientation alone cannot leak source vs
  target roles). -/
  flipAut : Alg ≃⋆ₐ[ℂ] Alg
  /-- Involution law for `flipAut` (`T² = id`). -/
  flipAut_involutive : ∀ x, flipAut (flipAut x) = x
  /-- Action of `flipAut` swapping forward and backward directed communication. -/
  flipAut_fwd : flipAut fwd = star fwd
  /-- Internal `ℤ₂` signed-flux / parity automorphism `C : fwd ↦ -fwd` (Axiom 3, rules out sign and
  parity asymmetry in edge contributions so the sign of added flux cannot leak source vs target
  roles). -/
  signAut : Alg ≃⋆ₐ[ℂ] Alg
  /-- Involution law for `signAut` (`C² = id`). -/
  signAut_involutive : ∀ x, signAut (signAut x) = x
  /-- Action of `signAut` negating directed communication. -/
  signAut_fwd : signAut fwd = -fwd
  /-- Uniform interaction scale (Axiom 3, non-vanishing powers of `fwd` admit a positive exponential
  lower bound, ruling out decaying edge weights that would distinguish nodes). -/
  uniform_scale : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, fwd ^ k ≠ 0 → c ^ k ≤ ‖fwd ^ k‖
  /-- Uniform `k`-step bond strength (Axiom 3, every power `fwd ^ k` is a scaled partial isometry,
  so all active `k`-step causal paths share the single singular value `‖fwd ^ k‖` while still
  allowing non-commuting mixing angles `‖fwd ^ k‖ < ‖fwd‖ ^ k`). -/
  power_scaled_partial_isometry :
    ∀ k : ℕ, fwd ^ k * star (fwd ^ k) * fwd ^ k = ((‖fwd ^ k‖ ^ 2 : ℝ) : ℂ) • fwd ^ k
  /-- Trivial center (Axioms 1 and 3, every central element of `Alg` is a scalar multiple of `1`,
  ruling out distinguishable superselection sectors and `c₀`-direct sums). -/
  trivial_center : ∀ z : Alg, (∀ x : Alg, Commute z x) → ∃ c : ℂ, z = c • (1 : Alg)
  /-- `Alg` is internally generated as a unital C⋆-algebra by `fwd` (Axioms 1 and 4). -/
  generated : StarAlgebra.elemental ℂ fwd = ⊤
  /-- `1 - z • fwd` is invertible for every complex coupling `z` (Axiom 5). -/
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

/-- Klein four-group commutativity `T ∘ C = C ∘ T` on all of `B.Alg`, derived from `B.generated` and
continuity of `flipAut` and `signAut`. -/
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

private theorem exists_smul_one_of_fwd_eq_zero_aux (hf : B.fwd = 0) (x : B.Alg) :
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

/-- Every nilpotent self-adjoint observable in `B.Alg` vanishes. -/
theorem eq_zero_of_isSelfAdjoint_of_pow_eq_zero {x : B.Alg} (hx : IsSelfAdjoint x)
    {m : ℕ} (hm : x ^ m = 0) : x = 0 := by
  have hnorm_pow : ∀ k : ℕ, ‖x ^ (2 ^ k)‖ = ‖x‖ ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsq : x ^ (2 ^ (k + 1)) = star (x ^ (2 ^ k)) * x ^ (2 ^ k) := by
        rw [pow_succ, pow_mul, sq, (hx.pow (2 ^ k)).star_eq]
      rw [hsq, CStarRing.norm_star_mul_self, ih, pow_succ, pow_mul, sq]
  have hk : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
  have hpow0 : x ^ (2 ^ m) = 0 := by
    rw [← Nat.add_sub_of_le hk, pow_add, hm, zero_mul]
  have hnk : ‖x‖ ^ (2 ^ m) = 0 := by rw [← hnorm_pow m, hpow0, norm_zero]
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnk)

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

/-- `B.bwd` is nilpotent with the same index as `B.fwd`. -/
theorem isNilpotent_bwd : IsNilpotent B.bwd := by
  rcases B.isNilpotent_fwd with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  rw [bwd, ← star_pow, hd, star_zero]

/-- Minimal causal depth `d : ℕ` such that `B.fwd ^ d = 0`. -/
noncomputable def causalDepth : ℕ :=
  @Nat.find (fun d ↦ B.fwd ^ d = 0) (Classical.decPred _) B.isNilpotent_fwd

/-- `B.fwd ^ B.causalDepth = 0`. -/
theorem fwd_pow_causalDepth : B.fwd ^ B.causalDepth = 0 :=
  @Nat.find_spec (fun d ↦ B.fwd ^ d = 0) (Classical.decPred _) B.isNilpotent_fwd

/-- `B.fwd ^ k ≠ 0` for every `k < B.causalDepth`. -/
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

/-- `B.Alg` is commutative if and only if `B.fwd = 0`. -/
theorem commute_all_iff_fwd_eq_zero : (∀ x y : B.Alg, Commute x y) ↔ B.fwd = 0 := by
  constructor
  · intro hcomm
    exact B.commute_bwd_fwd_iff_fwd_eq_zero.mp (hcomm B.bwd B.fwd)
  · intro hf x y
    rcases B.exists_smul_one_of_fwd_eq_zero_aux hf x with ⟨cx, rfl⟩
    rcases B.exists_smul_one_of_fwd_eq_zero_aux hf y with ⟨cy, rfl⟩
    change (cx • (1 : B.Alg)) * (cy • 1) = (cy • 1) * (cx • 1)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm cx cy]

/-- `B.Alg` is non-commutative if and only if `B.fwd ≠ 0`. -/
theorem exists_not_commute_iff_fwd_ne_zero : (∃ x y : B.Alg, ¬ Commute x y) ↔ B.fwd ≠ 0 := by
  constructor
  · rintro ⟨x, y, hnc⟩ hf
    exact hnc (B.commute_all_iff_fwd_eq_zero.mpr hf x y)
  · intro hf
    by_contra hall
    push Not at hall
    exact hf (B.commute_all_iff_fwd_eq_zero.mp hall)

/-- Every observable in `B.Alg` is a scalar multiple of `1` if and only if `B.Alg` is
commutative. -/
theorem exists_smul_one_iff_commute :
    (∀ x : B.Alg, ∃ c : ℂ, x = c • (1 : B.Alg)) ↔ ∀ x y : B.Alg, Commute x y := by
  constructor
  · intro h x y
    rcases h x with ⟨cx, rfl⟩
    rcases h y with ⟨cy, rfl⟩
    change (cx • (1 : B.Alg)) * (cy • 1) = (cy • 1) * (cx • 1)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm cx cy]
  · intro hcomm x
    exact B.exists_smul_one_of_fwd_eq_zero_aux (B.commute_all_iff_fwd_eq_zero.mp hcomm) x

/-- `B.symGen` and `B.fluxGen` fail to commute if and only if `B.Alg` is non-commutative. -/
theorem not_commute_symGen_fluxGen_iff :
    ¬ Commute B.symGen B.fluxGen ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  rw [B.exists_not_commute_iff_fwd_ne_zero]
  exact not_congr B.commute_symGen_fluxGen_iff_fwd_eq_zero

/-- Any observable commuting with both `B.fwd` and `B.bwd` is central, hence a scalar multiple of
`1`. -/
theorem exists_smul_one_of_commute_fwd_bwd {z : B.Alg}
    (hf : Commute z B.fwd) (hb : Commute z B.bwd) :
    ∃ c : ℂ, z = c • (1 : B.Alg) := by
  let S : StarSubalgebra ℂ B.Alg :=
    { carrier := { x : B.Alg | Commute z x ∧ Commute z (star x) }
      mul_mem' := fun {a b} ha hb' ↦ by
        refine ⟨ha.1.mul_right hb'.1, ?_⟩
        rw [star_mul]
        exact hb'.2.mul_right ha.2
      one_mem' := by
        refine ⟨Commute.one_right z, ?_⟩
        rw [star_one]
        exact Commute.one_right z
      add_mem' := fun {a b} ha hb' ↦ by
        refine ⟨ha.1.add_right hb'.1, ?_⟩
        rw [star_add]
        exact ha.2.add_right hb'.2
      zero_mem' := by
        refine ⟨Commute.zero_right z, ?_⟩
        rw [star_zero]
        exact Commute.zero_right z
      algebraMap_mem' := fun c ↦ by
        refine ⟨?_, ?_⟩
        · change z * algebraMap ℂ B.Alg c = algebraMap ℂ B.Alg c * z
          exact (Algebra.commutes c z).symm
        · rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
          change z * algebraMap ℂ B.Alg (star c) = algebraMap ℂ B.Alg (star c) * z
          exact (Algebra.commutes (star c) z).symm
      star_mem' := fun {a} ha ↦ by
        refine ⟨ha.2, ?_⟩
        rw [star_star]
        exact ha.1 }
  have hfwd : B.fwd ∈ S := ⟨hf, hb⟩
  have hle_adjoin : StarAlgebra.adjoin ℂ ({B.fwd} : Set B.Alg) ≤ S := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hfwd
  have hclosed : IsClosed (S : Set B.Alg) := by
    have h1 : IsClosed { x : B.Alg | z * x = x * z } :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have h2 : IsClosed { x : B.Alg | z * star x = star x * z } :=
      isClosed_eq (continuous_const.mul continuous_star) (continuous_star.mul continuous_const)
    exact h1.inter h2
  have hle_elem : StarAlgebra.elemental ℂ B.fwd ≤ S :=
    StarSubalgebra.topologicalClosure_minimal hle_adjoin hclosed
  apply B.trivial_center z
  intro x
  have hx : x ∈ S := by
    have hmem : x ∈ StarAlgebra.elemental ℂ B.fwd := by
      rw [B.generated]
      trivial
    exact hle_elem hmem
  exact hx.1

/-- `B.fwd * B.bwd * B.fwd = ‖B.fwd‖² • B.fwd`. -/
theorem scaled_partial_isometry :
    B.fwd * B.bwd * B.fwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.fwd := by
  have h := B.power_scaled_partial_isometry 1
  rw [pow_one, star_fwd] at h
  exact h

/-- The CAR identity `B.bwd * B.fwd + B.fwd * B.bwd = ‖B.fwd‖² • 1` holds if and only if
`B.fwd ^ 2 = 0`. -/
theorem bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero :
    B.bwd * B.fwd + B.fwd * B.bwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) ↔ B.fwd ^ 2 = 0 := by
  constructor
  · intro hcar
    by_cases hf : B.fwd = 0
    · simp [hf]
    · have hr : ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf))
      have hmul := congrArg (· * B.fwd) hcar
      rw [add_mul, B.scaled_partial_isometry, smul_mul_assoc, one_mul] at hmul
      have hbf2 : B.bwd * B.fwd * B.fwd = 0 := add_eq_right.mp hmul
      have hff : B.fwd * (B.bwd * B.fwd * B.fwd) = 0 := by rw [hbf2, mul_zero]
      have hassoc : B.fwd * (B.bwd * B.fwd * B.fwd) = (B.fwd * B.bwd * B.fwd) * B.fwd := by
        simp only [mul_assoc]
      rw [hassoc, B.scaled_partial_isometry, smul_mul_assoc, ← sq] at hff
      exact (smul_eq_zero.mp hff).resolve_left hr
  · intro h2
    have hsq : B.fwd * B.fwd = 0 := by rwa [sq] at h2
    have hb2 : B.bwd * B.bwd = 0 := by
      have h := congrArg star hsq
      simpa [star_mul] using h
    have hcf : Commute (B.bwd * B.fwd + B.fwd * B.bwd) B.fwd := by
      change (B.bwd * B.fwd + B.fwd * B.bwd) * B.fwd =
        B.fwd * (B.bwd * B.fwd + B.fwd * B.bwd)
      rw [add_mul, mul_add, mul_assoc B.bwd, hsq, mul_zero, zero_add,
        ← mul_assoc B.fwd B.fwd, hsq, zero_mul, add_zero, mul_assoc]
    have hcb : Commute (B.bwd * B.fwd + B.fwd * B.bwd) B.bwd := by
      change (B.bwd * B.fwd + B.fwd * B.bwd) * B.bwd =
        B.bwd * (B.bwd * B.fwd + B.fwd * B.bwd)
      rw [add_mul, mul_add, mul_assoc B.fwd, hb2, mul_zero, add_zero,
        ← mul_assoc B.bwd B.bwd, hb2, zero_mul, zero_add, mul_assoc]
    rcases B.exists_smul_one_of_commute_fwd_bwd hcf hcb with ⟨c, hc⟩
    by_cases hf : B.fwd = 0
    · simp [bwd, hf]
    · have hmul : (B.bwd * B.fwd + B.fwd * B.bwd) * B.fwd = c • B.fwd := by
        rw [hc, smul_mul_assoc, one_mul]
      have hlhs : (B.bwd * B.fwd + B.fwd * B.bwd) * B.fwd =
          ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.fwd := by
        rw [add_mul, mul_assoc B.bwd, hsq, mul_zero, zero_add, B.scaled_partial_isometry]
      have heq : (c - ((‖B.fwd‖ ^ 2 : ℝ) : ℂ)) • B.fwd = 0 := by
        rw [sub_smul, ← hmul, hlhs, sub_self]
      have hc_eq : c = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) :=
        sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hf)
      rwa [hc_eq] at hc

/-- Wagner's quadratic commutator identity holds internally on `B.Alg` if and only if
`B.fwd ^ 2 = 0`. -/
theorem commute_sq_commutator_iff_fwd_sq_eq_zero :
    (∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z) ↔ B.fwd ^ 2 = 0 := by
  constructor
  · intro hwag
    by_cases hf : B.fwd = 0
    · simp [hf]
    · have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      have hr2_ne : (‖B.fwd‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hr_ne
      let invr : ℂ := (((‖B.fwd‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)
      let P : B.Alg := invr • (B.bwd * B.fwd)
      let Q : B.Alg := invr • (B.fwd * B.bwd)
      have hinvr_mul : invr * ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) = 1 := by
        simp only [invr, ← Complex.ofReal_mul, inv_mul_cancel₀ hr2_ne, Complex.ofReal_one]
      have hP_sq : P * P = P := by
        simp only [P, smul_mul_smul_comm]
        have hbf : (B.bwd * B.fwd) * (B.bwd * B.fwd) =
            ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (B.bwd * B.fwd) := by
          calc
            (B.bwd * B.fwd) * (B.bwd * B.fwd) = B.bwd * (B.fwd * B.bwd * B.fwd) := by
              simp only [mul_assoc]
            _ = B.bwd * (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.fwd) := by rw [B.scaled_partial_isometry]
            _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (B.bwd * B.fwd) := by rw [mul_smul_comm]
        rw [hbf, smul_smul, mul_assoc, hinvr_mul, mul_one]
      have hQ_sq : Q * Q = Q := by
        simp only [Q, smul_mul_smul_comm]
        have hfb : (B.fwd * B.bwd) * (B.fwd * B.bwd) =
            ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (B.fwd * B.bwd) := by
          calc
            (B.fwd * B.bwd) * (B.fwd * B.bwd) = (B.fwd * B.bwd * B.fwd) * B.bwd := by
              simp only [mul_assoc]
            _ = (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.fwd) * B.bwd := by rw [B.scaled_partial_isometry]
            _ = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (B.fwd * B.bwd) := by rw [smul_mul_assoc]
        rw [hfb, smul_smul, mul_assoc, hinvr_mul, mul_one]
      have hP_star : star P = P := by
        simp only [P, invr, star_smul, star_mul, star_fwd, star_bwd, Complex.star_def,
          Complex.conj_ofReal]
      have hQ_star : star Q = Q := by
        simp only [Q, invr, star_smul, star_mul, star_fwd, star_bwd, Complex.star_def,
          Complex.conj_ofReal]
      have hQ_fwd : Q * B.fwd = B.fwd := by
        simp only [Q, smul_mul_assoc, B.scaled_partial_isometry, smul_smul, hinvr_mul, one_smul]
      have hcent : ∀ z : B.Alg, Commute ((Q - P) ^ 2) z := by
        have hqp : (Q - P) ^ 2 = (invr * invr) • ((B.fwd * B.bwd - B.bwd * B.fwd) ^ 2) := by
          simp only [Q, P, ← smul_sub, sq, smul_mul_smul_comm]
        intro z
        rw [hqp]
        exact (hwag B.fwd B.bwd z).smul_left (invr * invr)
      rcases B.trivial_center ((Q - P) ^ 2) hcent with ⟨c, hc⟩
      have hd2 : 2 ≤ B.causalDepth := by
        by_contra hlt
        have hd1 : B.causalDepth = 1 := by have := B.one_le_causalDepth; omega
        exact hf (B.causalDepth_eq_one_iff_fwd_eq_zero.mp hd1)
      let A : B.Alg := B.fwd ^ (B.causalDepth - 1)
      have hA_ne : A ≠ 0 := B.fwd_pow_ne_zero_of_lt_causalDepth (by omega)
      have hQA : Q * A = A := by
        have hdecomp : B.causalDepth - 1 = 1 + (B.causalDepth - 2) := by omega
        change Q * B.fwd ^ (B.causalDepth - 1) = B.fwd ^ (B.causalDepth - 1)
        rw [hdecomp, pow_add, pow_one, ← mul_assoc, hQ_fwd]
      have hPA : P * A = 0 := by
        have hfA : B.fwd * A = 0 := by
          change B.fwd * B.fwd ^ (B.causalDepth - 1) = 0
          rw [← pow_succ', show B.causalDepth - 1 + 1 = B.causalDepth by omega,
            B.fwd_pow_causalDepth]
        simp only [P, smul_mul_assoc, mul_assoc, hfA, mul_zero, smul_zero]
      have hQPA : (Q - P) * A = A := by rw [sub_mul, hQA, hPA, sub_zero]
      have hQP2A : (Q - P) ^ 2 * A = A := by rw [sq, mul_assoc, hQPA, hQPA]
      have hcA : c • A = A := by
        have h := congrArg (· * A) hc.symm
        rw [hQP2A, smul_mul_assoc, one_mul] at h
        exact h
      have hc1 : c = 1 := by
        have hsub : (c - 1) • A = 0 := by rw [sub_smul, one_smul, hcA, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hA_ne)
      rw [hc1, one_smul] at hc
      have hQP_exp : Q + P - Q * P - P * Q = 1 := by
        calc
          Q + P - Q * P - P * Q = (Q - P) ^ 2 := by
            rw [sq, sub_mul, mul_sub, mul_sub, hQ_sq, hP_sq]
            abel
          _ = 1 := hc
      have hPQP : P * Q * P = 0 := by
        have h := congrArg (fun x ↦ P * x * P) hQP_exp
        simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, mul_assoc] at h
        rw [← mul_assoc P P (Q * P), hP_sq, hP_sq] at h
        have h3 : P * (Q * P) = 0 := by
          have h4 : P - P * (Q * P) = P := by
            calc
              P - P * (Q * P) = P * (Q * P) + P - P * (Q * P) - P * (Q * P) := by abel
              _ = P := h
          exact sub_eq_self.mp h4
        simpa only [mul_assoc] using h3
      have hQP0 : Q * P = 0 := by
        have hst : star (Q * P) * (Q * P) = 0 := by
          rw [star_mul, hP_star, hQ_star, mul_assoc, ← mul_assoc Q Q P, hQ_sq, ← mul_assoc, hPQP]
        have hn : ‖Q * P‖ * ‖Q * P‖ = 0 := by
          rw [← CStarRing.norm_star_mul_self, hst, norm_zero]
        exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
      have hPQ0 : P * Q = 0 := by
        have h := congrArg star hQP0
        rwa [star_mul, hP_star, hQ_star, star_zero] at h
      have hsum1 : P + Q = 1 := by
        rw [hQP0, hPQ0, sub_zero, sub_zero, add_comm] at hQP_exp
        exact hQP_exp
      have hcar : B.bwd * B.fwd + B.fwd * B.bwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) := by
        have h := congrArg (((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • ·) hsum1
        simp only [P, Q, ← smul_add, smul_smul] at h
        rwa [mul_comm ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) invr, hinvr_mul, one_smul] at h
      exact B.bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero.mp hcar
  · intro h2 x y z
    by_cases hf : B.fwd = 0
    · have hxy : x * y - y * x = 0 := sub_eq_zero.mpr (B.commute_all_iff_fwd_eq_zero.mpr hf x y)
      rw [hxy, zero_pow (by norm_num)]
      exact Commute.zero_left z
    · have hr_ne : ‖B.fwd‖ ≠ 0 := norm_ne_zero_iff.mpr hf
      let V : B.Alg := ((‖B.fwd‖⁻¹ : ℝ) : ℂ) • B.fwd
      have hVV : V * V = 0 := by rw [smul_mul_smul_comm, ← sq B.fwd, h2, smul_zero]
      have hVsVs : star V * star V = 0 := by
        have h := congrArg star hVV
        rwa [star_mul, star_zero] at h
      have hcar : star V * V + V * star V = 1 := by
        have h := B.bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero.mpr h2
        have h1 : star V * V = (((‖B.fwd‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B.bwd * B.fwd) := by
          rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_fwd, smul_mul_smul_comm,
            ← Complex.ofReal_mul, ← sq, inv_pow]
        have h2' : V * star V = (((‖B.fwd‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B.fwd * B.bwd) := by
          rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_fwd, smul_mul_smul_comm,
            ← Complex.ofReal_mul, ← sq, inv_pow]
        rw [h1, h2', ← smul_add, h, smul_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), Complex.ofReal_one, one_smul]
      let e00 : B.Alg := V * star V
      let e11 : B.Alg := star V * V
      have hV_e11 : V * e11 = V := by
        have h := congrArg (V * ·) hcar
        rw [mul_add, mul_one, ← mul_assoc V V (star V), hVV, zero_mul, add_zero] at h
        exact h
      have hVs_e00 : star V * e00 = star V := by
        have h := congrArg (star V * ·) hcar
        rw [mul_add, mul_one, ← mul_assoc (star V) (star V) V, hVsVs, zero_mul, zero_add] at h
        exact h
      have he00_V : e00 * V = V := by simpa only [e00, e11, mul_assoc] using hV_e11
      have he11_Vs : e11 * star V = star V := by simpa only [e00, e11, mul_assoc] using hVs_e00
      have he00_sq : e00 * e00 = e00 := by
        change (V * star V) * (V * star V) = V * star V
        rw [mul_assoc V (star V) (V * star V), ← mul_assoc (star V) V (star V)]
        simpa only [e00, e11, mul_assoc] using congrArg (· * star V) hV_e11
      have he11_sq : e11 * e11 = e11 := by
        change (star V * V) * (star V * V) = star V * V
        simpa only [e00, e11, mul_assoc] using congrArg (· * V) hVs_e00
      have he00_e11 : e00 * e11 = 0 := by
        change (V * star V) * (star V * V) = 0
        rw [mul_assoc V (star V), ← mul_assoc (star V) (star V), hVsVs, zero_mul, mul_zero]
      have he11_e00 : e11 * e00 = 0 := by
        change (star V * V) * (V * star V) = 0
        rw [mul_assoc (star V) V, ← mul_assoc V V, hVV, zero_mul, mul_zero]
      have hV_e00 : V * e00 = 0 := by
        change V * (V * star V) = 0
        rw [← mul_assoc, hVV, zero_mul]
      have he11_V : e11 * V = 0 := by
        change (star V * V) * V = 0
        rw [mul_assoc, hVV, mul_zero]
      have hVs_e11 : star V * e11 = 0 := by
        change star V * (star V * V) = 0
        rw [← mul_assoc, hVsVs, zero_mul]
      have he00_Vs : e00 * star V = 0 := by
        change (V * star V) * star V = 0
        rw [mul_assoc, hVsVs, mul_zero]
      have hVVs : V * star V = e00 := rfl
      have hVsV : star V * V = e11 := rfl
      let S : StarSubalgebra ℂ B.Alg :=
        { carrier := { w : B.Alg | ∃ a b c d : ℂ, w = a • e00 + b • V + c • star V + d • e11 }
          mul_mem' := by
            rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
            refine ⟨a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂, c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂, ?_⟩
            simp only [add_mul, mul_add, smul_mul_smul_comm, add_smul]
            rw [he00_sq, he00_V, he00_Vs, he00_e11, hV_e00, hVV, hVVs, hV_e11,
              hVs_e00, hVsV, hVsVs, hVs_e11, he11_e00, he11_V, he11_Vs, he11_sq]
            simp only [smul_zero, add_zero, zero_add]
            abel
          one_mem' := ⟨1, 0, 0, 1, by simp [add_comm e00 e11, hcar, e00, e11]⟩
          add_mem' := by
            rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
            refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, ?_⟩
            simp only [add_smul]
            abel
          zero_mem' := ⟨0, 0, 0, 0, by simp⟩
          algebraMap_mem' := fun k ↦
            ⟨k, 0, 0, k, by
              rw [Algebra.algebraMap_eq_smul_one, zero_smul, zero_smul, add_zero, add_zero,
                ← smul_add, add_comm e00 e11, hcar]⟩
          star_mem' := by
            rintro _ ⟨a, b, c, d, rfl⟩
            refine ⟨star a, star c, star b, star d, ?_⟩
            have hse00 : star e00 = e00 := by simp [e00]
            have hse11 : star e11 = e11 := by simp [e11]
            simp only [star_add, star_smul, hse00, hse11, star_star]
            abel }
      have hfwd_mem : B.fwd ∈ S := by
        refine ⟨0, ((‖B.fwd‖ : ℝ) : ℂ), 0, 0, ?_⟩
        simp only [V, zero_smul, zero_add, add_zero, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hr_ne, Complex.ofReal_one, one_smul]
      have hspan : S.toSubalgebra.toSubmodule ≤
          Submodule.span ℂ ({e00, V, star V, e11} : Set B.Alg) := by
        rintro _ ⟨a, b, c, d, rfl⟩
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hfd : FiniteDimensional ℂ (Submodule.span ℂ ({e00, V, star V, e11} : Set B.Alg)) :=
        FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
      have hS_fin : FiniteDimensional ℂ S.toSubalgebra.toSubmodule :=
        Submodule.finiteDimensional_of_le hspan
      have hclosed : IsClosed (S : Set B.Alg) :=
        Submodule.isClosed_of_finiteDimensional S.toSubalgebra.toSubmodule
      have htop : S = ⊤ := top_unique (by
        rw [← B.generated]
        exact StarSubalgebra.topologicalClosure_minimal
          (StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr hfwd_mem)) hclosed)
      have hx : x ∈ S := by rw [htop]; trivial
      have hy : y ∈ S := by rw [htop]; trivial
      rcases hx with ⟨a₁, b₁, c₁, d₁, rfl⟩
      rcases hy with ⟨a₂, b₂, c₂, d₂, rfl⟩
      let α : ℂ := b₁ * c₂ - c₁ * b₂
      let β : ℂ := (a₁ - d₁) * b₂ - (a₂ - d₂) * b₁
      let γ : ℂ := (d₁ - a₁) * c₂ - (d₂ - a₂) * c₁
      have hcomm_eq :
          (a₁ • e00 + b₁ • V + c₁ • star V + d₁ • e11) *
            (a₂ • e00 + b₂ • V + c₂ • star V + d₂ • e11) -
          (a₂ • e00 + b₂ • V + c₂ • star V + d₂ • e11) *
            (a₁ • e00 + b₁ • V + c₁ • star V + d₁ • e11) =
          α • e00 + β • V + γ • star V + (-α) • e11 := by
        simp only [add_mul, mul_add, smul_mul_smul_comm]
        rw [he00_sq, he00_V, he00_Vs, he00_e11, hV_e00, hVV, hVVs, hV_e11,
          hVs_e00, hVsV, hVsVs, hVs_e11, he11_e00, he11_V, he11_Vs, he11_sq]
        simp only [smul_zero, add_zero, zero_add]
        simp only [α, β, γ]
        module
      have hsq_eq : (α • e00 + β • V + γ • star V + (-α) • e11) ^ 2 =
          (α * α + β * γ) • (1 : B.Alg) := by
        rw [sq]
        simp only [add_mul, mul_add, smul_mul_smul_comm]
        rw [he00_sq, he00_V, he00_Vs, he00_e11, hV_e00, hVV, hVVs, hV_e11,
          hVs_e00, hVsV, hVsVs, hVs_e11, he11_e00, he11_V, he11_Vs, he11_sq]
        simp only [smul_zero, add_zero, zero_add, ← hcar, smul_add]
        module
      rw [hcomm_eq, hsq_eq]
      exact (Commute.one_left z).smul_left (α * α + β * γ)

/-- The CAR identity `B.bwd * B.fwd + B.fwd * B.bwd = ‖B.fwd‖² • 1` holds if and only if `B.Alg`
satisfies Wagner's quadratic commutator identity. -/
theorem bwd_mul_fwd_add_fwd_mul_bwd_iff :
    B.bwd * B.fwd + B.fwd * B.bwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (1 : B.Alg) ↔
      ∀ x y z : B.Alg, Commute ((x * y - y * x) ^ 2) z :=
  B.bwd_mul_fwd_add_fwd_mul_bwd_iff_fwd_sq_eq_zero.trans
    B.commute_sq_commutator_iff_fwd_sq_eq_zero.symm

/-- Adjoint scaled partial-isometry law for every power `k`. -/
theorem bwd_pow_mul_fwd_pow_mul_bwd_pow (k : ℕ) :
    B.bwd ^ k * B.fwd ^ k * B.bwd ^ k = ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.bwd ^ k := by
  have h := congrArg star (B.power_scaled_partial_isometry k)
  simp only [star_mul, star_smul, star_pow, star_fwd, star_bwd, mul_assoc,
    Complex.star_def, Complex.conj_ofReal] at h
  simpa [mul_assoc] using h

/-- `B.bwd * B.fwd * B.bwd = ‖B.fwd‖² • B.bwd`. -/
theorem bwd_mul_fwd_mul_bwd :
    B.bwd * B.fwd * B.bwd = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • B.bwd := by
  have h := B.bwd_pow_mul_fwd_pow_mul_bwd_pow 1
  rw [pow_one, pow_one] at h
  exact h

/-- For every `k`, `B.bwd ^ k * B.fwd ^ k` is a scaled orthogonal projection. -/
theorem bwd_pow_mul_fwd_pow_sq (k : ℕ) :
    (B.bwd ^ k * B.fwd ^ k) * (B.bwd ^ k * B.fwd ^ k) =
      ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • (B.bwd ^ k * B.fwd ^ k) := by
  have hpi : B.fwd ^ k * B.bwd ^ k * B.fwd ^ k =
      ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ k := by
    have h := B.power_scaled_partial_isometry k
    rw [star_pow, star_fwd] at h
    exact h
  calc
    (B.bwd ^ k * B.fwd ^ k) * (B.bwd ^ k * B.fwd ^ k)
      = B.bwd ^ k * (B.fwd ^ k * B.bwd ^ k * B.fwd ^ k) := by simp only [mul_assoc]
    _ = B.bwd ^ k * (((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ k) := by rw [hpi]
    _ = ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • (B.bwd ^ k * B.fwd ^ k) := by rw [mul_smul_comm]

/-- For every `k`, `B.fwd ^ k * B.bwd ^ k` is a scaled orthogonal projection. -/
theorem fwd_pow_mul_bwd_pow_sq (k : ℕ) :
    (B.fwd ^ k * B.bwd ^ k) * (B.fwd ^ k * B.bwd ^ k) =
      ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • (B.fwd ^ k * B.bwd ^ k) := by
  have hpi : B.fwd ^ k * B.bwd ^ k * B.fwd ^ k =
      ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ k := by
    have h := B.power_scaled_partial_isometry k
    rw [star_pow, star_fwd] at h
    exact h
  calc
    (B.fwd ^ k * B.bwd ^ k) * (B.fwd ^ k * B.bwd ^ k)
      = (B.fwd ^ k * B.bwd ^ k * B.fwd ^ k) * B.bwd ^ k := by simp only [mul_assoc]
    _ = (((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ k) * B.bwd ^ k := by rw [hpi]
    _ = ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • (B.fwd ^ k * B.bwd ^ k) := by rw [smul_mul_assoc]

/-- `B.bwd * B.fwd` is a scaled orthogonal projection `(bwd * fwd)² = ‖fwd‖² • (bwd * fwd)`. -/
theorem bwd_mul_fwd_sq :
    (B.bwd * B.fwd) * (B.bwd * B.fwd) = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (B.bwd * B.fwd) := by
  have h := B.bwd_pow_mul_fwd_pow_sq 1
  rw [pow_one, pow_one] at h
  exact h

/-- `B.fwd * B.bwd` is a scaled orthogonal projection `(fwd * bwd)² = ‖fwd‖² • (fwd * bwd)`. -/
theorem fwd_mul_bwd_sq :
    (B.fwd * B.bwd) * (B.fwd * B.bwd) = ((‖B.fwd‖ ^ 2 : ℝ) : ℂ) • (B.fwd * B.bwd) := by
  have h := B.fwd_pow_mul_bwd_pow_sq 1
  rw [pow_one, pow_one] at h
  exact h

/-- `spectrum ℂ (B.bwd ^ k * B.fwd ^ k) ⊆ {0, ‖B.fwd ^ k‖²}`. -/
theorem spectrum_bwd_pow_mul_fwd_pow_subset (k : ℕ) :
    spectrum ℂ (B.bwd ^ k * B.fwd ^ k) ⊆ ({0, ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ)} : Set ℂ) := by
  intro μ hμ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hne
  rw [not_or] at hne
  rcases hne with ⟨hμ0, hμc⟩
  set c : ℂ := ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ)
  set x : B.Alg := B.bwd ^ k * B.fwd ^ k
  have hmc : μ - c ≠ 0 := sub_ne_zero.mpr hμc
  have hx2 : x * x = c • x := B.bwd_pow_mul_fwd_pow_sq k
  have hcoeff : μ * (μ⁻¹ * (μ - c)⁻¹) - μ⁻¹ - μ⁻¹ * (μ - c)⁻¹ * c = 0 := by
    have h1 : μ * (μ⁻¹ * (μ - c)⁻¹) = (μ - c)⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
    have h2 : (μ - c)⁻¹ - μ⁻¹ * (μ - c)⁻¹ * c = μ⁻¹ := by
      calc
        (μ - c)⁻¹ - μ⁻¹ * (μ - c)⁻¹ * c
          = μ⁻¹ * (μ - c)⁻¹ * μ - μ⁻¹ * (μ - c)⁻¹ * c := by
              rw [mul_right_comm μ⁻¹ (μ - c)⁻¹ μ, inv_mul_cancel₀ hμ0, one_mul]
        _ = μ⁻¹ * (μ - c)⁻¹ * (μ - c) := by rw [← mul_sub]
        _ = μ⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hmc, mul_one]
    rw [h1, sub_right_comm, h2, sub_self]
  let inv : B.Alg := μ⁻¹ • (1 : B.Alg) + (μ⁻¹ * (μ - c)⁻¹) • x
  have hmul_r : (algebraMap ℂ B.Alg μ - x) * inv = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add,
      smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hμ0, one_smul,
      smul_mul_smul_comm, one_mul, mul_smul_comm, mul_one,
      mul_smul_comm, hx2, smul_smul]
    have hcomb :
        (μ * (μ⁻¹ * (μ - c)⁻¹)) • x - (μ⁻¹ • x + ((μ⁻¹ * (μ - c)⁻¹) * c) • x) =
          (μ * (μ⁻¹ * (μ - c)⁻¹) - μ⁻¹ - μ⁻¹ * (μ - c)⁻¹ * c) • x := by
      rw [sub_smul, sub_smul, sub_add_eq_sub_sub]
    calc
      (1 + (μ * (μ⁻¹ * (μ - c)⁻¹)) • x) -
          (μ⁻¹ • x + ((μ⁻¹ * (μ - c)⁻¹) * c) • x)
        = 1 + ((μ * (μ⁻¹ * (μ - c)⁻¹)) • x -
            (μ⁻¹ • x + ((μ⁻¹ * (μ - c)⁻¹) * c) • x)) := by abel
      _ = 1 + (μ * (μ⁻¹ * (μ - c)⁻¹) - μ⁻¹ - μ⁻¹ * (μ - c)⁻¹ * c) • x := by rw [hcomb]
      _ = 1 := by rw [hcoeff, zero_smul, add_zero]
  have hmul_l : inv * (algebraMap ℂ B.Alg μ - x) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, add_mul, add_mul,
      smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hμ0, one_smul,
      smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, hx2, smul_smul]
    have hcoeff' : (μ⁻¹ * (μ - c)⁻¹) * μ - μ⁻¹ - (μ⁻¹ * (μ - c)⁻¹) * c = 0 := by
      rw [mul_comm (μ⁻¹ * (μ - c)⁻¹) μ]
      exact hcoeff
    have hcomb :
        ((μ⁻¹ * (μ - c)⁻¹) * μ) • x - (μ⁻¹ • x + ((μ⁻¹ * (μ - c)⁻¹) * c) • x) =
          ((μ⁻¹ * (μ - c)⁻¹) * μ - μ⁻¹ - (μ⁻¹ * (μ - c)⁻¹) * c) • x := by
      rw [sub_smul, sub_smul, sub_add_eq_sub_sub]
    calc
      (1 + ((μ⁻¹ * (μ - c)⁻¹) * μ) • x) -
          (μ⁻¹ • x + ((μ⁻¹ * (μ - c)⁻¹) * c) • x)
        = 1 + (((μ⁻¹ * (μ - c)⁻¹) * μ) • x -
            (μ⁻¹ • x + ((μ⁻¹ * (μ - c)⁻¹) * c) • x)) := by abel
      _ = 1 + ((μ⁻¹ * (μ - c)⁻¹) * μ - μ⁻¹ - (μ⁻¹ * (μ - c)⁻¹) * c) • x := by rw [hcomb]
      _ = 1 := by rw [hcoeff', zero_smul, add_zero]
  rw [spectrum.mem_iff] at hμ
  exact hμ ⟨⟨algebraMap ℂ B.Alg μ - x, inv, hmul_r, hmul_l⟩, rfl⟩

/-- `spectrum ℂ (B.bwd * B.fwd) ⊆ {0, ‖B.fwd‖²}`. -/
theorem spectrum_bwd_mul_fwd_subset :
    spectrum ℂ (B.bwd * B.fwd) ⊆ ({0, ((‖B.fwd‖ ^ 2 : ℝ) : ℂ)} : Set ℂ) := by
  have h := B.spectrum_bwd_pow_mul_fwd_pow_subset 1
  rw [pow_one, pow_one] at h
  exact h

end BoundedSystem

section ProductObstruction

/-- Any direct product `A₁ × A₂` of two nontrivial `ℂ`-algebras has a non-scalar central idempotent
`(1, 0)`, violating `trivial_center`. -/
theorem prod_not_trivial_center (A₁ A₂ : Type*) [Ring A₁] [Ring A₂] [Algebra ℂ A₁] [Algebra ℂ A₂]
    [Nontrivial A₁] [Nontrivial A₂] :
    (∀ y : A₁ × A₂, ((1 : A₁), (0 : A₂)) * y = y * ((1 : A₁), (0 : A₂))) ∧
    ∀ c : ℂ, ((1 : A₁), (0 : A₂)) ≠ c • (1 : A₁ × A₂) := by
  refine ⟨fun y ↦ ?_, fun c hc ↦ ?_⟩
  · ext
    · simp
    · simp
  · have h1 : (1 : A₁) = c • (1 : A₁) := congrArg Prod.fst hc
    have h2 : (0 : A₂) = c • (1 : A₂) := congrArg Prod.snd hc
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at h1
      exact one_ne_zero h1
    · have hinv := congrArg (fun a : A₂ ↦ c⁻¹ • a) h2.symm
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_zero] at hinv
      exact one_ne_zero hinv

end ProductObstruction

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- No `BoundedSystem` can be `*-isomorphic` to a direct product of two nontrivial `ℂ`-algebras. -/
theorem not_nonempty_starAlgEquiv_prod (A₁ A₂ : Type*) [Ring A₁] [Ring A₂]
    [StarRing A₁] [StarRing A₂] [Algebra ℂ A₁] [Algebra ℂ A₂]
    [Nontrivial A₁] [Nontrivial A₂] :
    IsEmpty (B.Alg ≃⋆ₐ[ℂ] A₁ × A₂) := by
  refine ⟨fun e ↦ ?_⟩
  rcases prod_not_trivial_center A₁ A₂ with ⟨hcent, hnot_scalar⟩
  let z : B.Alg := e.symm ((1 : A₁), (0 : A₂))
  have hz_cent : ∀ x : B.Alg, z * x = x * z := by
    intro x
    apply e.injective
    change e (z * x) = e (x * z)
    rw [map_mul e, map_mul e]
    simp only [z, e.apply_symm_apply]
    exact hcent (e x)
  rcases B.trivial_center z hz_cent with ⟨c, hc⟩
  have hprod : ((1 : A₁), (0 : A₂)) = c • (1 : A₁ × A₂) := by
    have h := congrArg e hc
    simpa [z, map_smul, map_one] using h
  exact hnot_scalar c hprod

/-- Closed `*-subalgebra` of `signAut`-even observables `{ x | B.signAut x = x }`. -/
def signFixedSubalgebra : StarSubalgebra ℂ B.Alg where
  carrier := { x : B.Alg | B.signAut x = x }
  mul_mem' {a b} ha hb := by
    change B.signAut (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one B.signAut
  add_mem' {a b} ha hb := by
    change B.signAut (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := map_zero B.signAut
  algebraMap_mem' c := by
    change B.signAut (algebraMap ℂ B.Alg c) = algebraMap ℂ B.Alg c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  star_mem' {a} ha := by
    change B.signAut (star a) = star a
    rw [map_star, ha]

theorem isClosed_signFixedSubalgebra : IsClosed (B.signFixedSubalgebra : Set B.Alg) :=
  isClosed_eq B.signAut_continuous continuous_id

theorem fwd_not_mem_signFixedSubalgebra_iff :
    B.fwd ∉ B.signFixedSubalgebra ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  rw [B.exists_not_commute_iff_fwd_ne_zero]
  constructor
  · intro hnot hf
    exact hnot (by rw [hf]; exact B.signFixedSubalgebra.zero_mem)
  · intro hf hmem
    change B.signAut B.fwd = B.fwd at hmem
    rw [B.signAut_fwd] at hmem
    have h2 : (2 : ℂ) • B.fwd = 0 := by
      rw [two_smul]
      calc
        B.fwd + B.fwd = -B.fwd + B.fwd := by rw [hmem]
        _ = 0 := neg_add_cancel B.fwd
    have hinv := congrArg (fun a : B.Alg ↦ ((2 : ℂ)⁻¹) • a) h2
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at hinv
    exact hf hinv

theorem signFixedSubalgebra_ne_top_iff :
    B.signFixedSubalgebra ≠ ⊤ ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine top_unique fun x _ ↦ ?_
    rcases B.exists_smul_one_iff_commute.mpr hall x with ⟨c, rfl⟩
    exact B.signFixedSubalgebra.smul_mem B.signFixedSubalgebra.one_mem c
  · intro hnc htop
    have hmem : B.fwd ∈ B.signFixedSubalgebra := by rw [htop]; trivial
    exact (B.fwd_not_mem_signFixedSubalgebra_iff.mpr hnc) hmem

/-- Every even forward power `B.fwd ^ (2 * k)` generates a subalgebra trapped inside
`B.signFixedSubalgebra`. -/
theorem elemental_fwd_even_pow_le_signFixed (k : ℕ) :
    StarAlgebra.elemental ℂ (B.fwd ^ (2 * k)) ≤ B.signFixedSubalgebra := by
  have hmem : B.fwd ^ (2 * k) ∈ B.signFixedSubalgebra := by
    change B.signAut (B.fwd ^ (2 * k)) = B.fwd ^ (2 * k)
    rw [map_pow, B.signAut_fwd, Even.neg_pow ⟨k, two_mul k⟩]
  have hle_adjoin : StarAlgebra.adjoin ℂ ({B.fwd ^ (2 * k)} : Set B.Alg) ≤
      B.signFixedSubalgebra := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hmem
  exact StarSubalgebra.topologicalClosure_minimal hle_adjoin B.isClosed_signFixedSubalgebra

/-- An even power `B.fwd ^ (2 * k)` fails to generate `B.fwd` if and only if `B.Alg` is
non-commutative. -/
theorem fwd_not_mem_elemental_fwd_even_pow_iff (k : ℕ) :
    B.fwd ∉ StarAlgebra.elemental ℂ (B.fwd ^ (2 * k)) ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · intro hnot
    rw [B.exists_not_commute_iff_fwd_ne_zero]
    intro hf
    exact hnot (by rw [hf]; exact (StarAlgebra.elemental ℂ _).zero_mem)
  · intro hnc hmem
    exact (B.fwd_not_mem_signFixedSubalgebra_iff.mpr hnc)
      (B.elemental_fwd_even_pow_le_signFixed k hmem)

theorem elemental_fwd_even_pow_ne_top_iff (k : ℕ) :
    StarAlgebra.elemental ℂ (B.fwd ^ (2 * k)) ≠ ⊤ ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine top_unique fun x _ ↦ ?_
    rcases B.exists_smul_one_iff_commute.mpr hall x with ⟨c, rfl⟩
    exact (StarAlgebra.elemental ℂ _).smul_mem (StarAlgebra.elemental ℂ _).one_mem c
  · intro hnc htop
    have hmem : B.fwd ∈ StarAlgebra.elemental ℂ (B.fwd ^ (2 * k)) := by rw [htop]; trivial
    exact ((B.fwd_not_mem_elemental_fwd_even_pow_iff k).mpr hnc) hmem

/-- Closed `*-subalgebra` of `flipAut`-invariant observables `{ x | B.flipAut x = x }`. -/
def flipFixedSubalgebra : StarSubalgebra ℂ B.Alg where
  carrier := { x : B.Alg | B.flipAut x = x }
  mul_mem' {a b} ha hb := by
    change B.flipAut (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one B.flipAut
  add_mem' {a b} ha hb := by
    change B.flipAut (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := map_zero B.flipAut
  algebraMap_mem' c := by
    change B.flipAut (algebraMap ℂ B.Alg c) = algebraMap ℂ B.Alg c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  star_mem' {a} ha := by
    change B.flipAut (star a) = star a
    rw [map_star, ha]

theorem isClosed_flipFixedSubalgebra : IsClosed (B.flipFixedSubalgebra : Set B.Alg) :=
  isClosed_eq B.flipAut_continuous continuous_id

theorem fluxGen_not_mem_flipFixedSubalgebra_iff :
    B.fluxGen ∉ B.flipFixedSubalgebra ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  rw [B.exists_not_commute_iff_fwd_ne_zero]
  constructor
  · intro hnot hf
    have hflux0 : B.fluxGen = 0 := by rw [fluxGen, bwd, hf, star_zero, sub_self, smul_zero]
    exact hnot (by rw [hflux0]; exact B.flipFixedSubalgebra.zero_mem)
  · intro hf hmem
    change B.flipAut B.fluxGen = B.fluxGen at hmem
    rw [B.flipAut_fluxGen] at hmem
    have h2 : (2 : ℂ) • B.fluxGen = 0 := by
      rw [two_smul]
      calc
        B.fluxGen + B.fluxGen = -B.fluxGen + B.fluxGen := by rw [hmem]
        _ = 0 := neg_add_cancel B.fluxGen
    have hinv := congrArg (fun a : B.Alg ↦ ((2 : ℂ)⁻¹) • a) h2
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at hinv
    have hcomm : Commute B.symGen B.fluxGen := by
      rw [hinv]
      exact Commute.zero_right _
    exact hf (B.commute_symGen_fluxGen_iff_fwd_eq_zero.mp hcomm)

theorem elemental_symGen_le_flipFixed :
    StarAlgebra.elemental ℂ B.symGen ≤ B.flipFixedSubalgebra := by
  have hmem : B.symGen ∈ B.flipFixedSubalgebra := B.flipAut_symGen
  have hle_adjoin : StarAlgebra.adjoin ℂ ({B.symGen} : Set B.Alg) ≤ B.flipFixedSubalgebra := by
    rw [StarAlgebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hmem
  exact StarSubalgebra.topologicalClosure_minimal hle_adjoin B.isClosed_flipFixedSubalgebra

/-- The time-symmetric generator `B.symGen` fails to generate `B.fluxGen` if and only if `B.Alg` is
non-commutative. -/
theorem fluxGen_not_mem_elemental_symGen_iff :
    B.fluxGen ∉ StarAlgebra.elemental ℂ B.symGen ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · intro hnot
    rw [B.exists_not_commute_iff_fwd_ne_zero]
    intro hf
    have hflux0 : B.fluxGen = 0 := by rw [fluxGen, bwd, hf, star_zero, sub_self, smul_zero]
    exact hnot (by rw [hflux0]; exact (StarAlgebra.elemental ℂ _).zero_mem)
  · intro hnc hmem
    exact (B.fluxGen_not_mem_flipFixedSubalgebra_iff.mpr hnc) (B.elemental_symGen_le_flipFixed hmem)

theorem elemental_symGen_ne_top_iff :
    StarAlgebra.elemental ℂ B.symGen ≠ ⊤ ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine top_unique fun x _ ↦ ?_
    rcases B.exists_smul_one_iff_commute.mpr hall x with ⟨c, rfl⟩
    exact (StarAlgebra.elemental ℂ _).smul_mem (StarAlgebra.elemental ℂ _).one_mem c
  · intro hnc htop
    have hmem : B.fluxGen ∈ StarAlgebra.elemental ℂ B.symGen := by rw [htop]; trivial
    exact (B.fluxGen_not_mem_elemental_symGen_iff.mpr hnc) hmem

private def noValley : List ℕ → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest => (a < b ∨ c < b) ∧ noValley (b :: c :: rest)

private def isStrictDec : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b < a ∧ isStrictDec (b :: rest)

private theorem length_le_head_of_isStrictDec :
    ∀ (b : ℕ) (rest : List ℕ), (∀ x ∈ b :: rest, 1 ≤ x) → isStrictDec (b :: rest) →
      (b :: rest).length ≤ b
  | b, [], hpos, _ => hpos b List.mem_cons_self
  | b, c :: rest, hpos, ⟨hcb, hdec⟩ => by
    have ih := length_le_head_of_isStrictDec c rest
      (fun x hx ↦ hpos x (List.mem_cons_of_mem b hx)) hdec
    change (c :: rest).length + 1 ≤ b
    omega

private theorem isStrictDec_of_noValley_of_ge :
    ∀ (a b : ℕ) (rest : List ℕ), b ≤ a → noValley (a :: b :: rest) → isStrictDec (b :: rest)
  | _, _, [], _, _ => trivial
  | a, b, c :: rest, hba, ⟨hstep, hnv'⟩ => by
    have hcb : c < b := hstep.resolve_left (not_lt.mpr hba)
    exact ⟨hcb, isStrictDec_of_noValley_of_ge b c rest (le_of_lt hcb) hnv'⟩

private theorem length_le_two_mul_of_noValley (d : ℕ) :
    ∀ (rs : List ℕ), (∀ x ∈ rs, 1 ≤ x ∧ x < d) → noValley rs →
      match rs with
      | [] => rs.length ≤ 2 * d
      | a :: _ => rs.length ≤ (d - a) + d
  | [], _, _ => Nat.zero_le _
  | [a], hb, _ => by
    have ha := hb a List.mem_cons_self
    change 1 ≤ (d - a) + d
    omega
  | a :: b :: rest, hb, hnv => by
    have ha := hb a List.mem_cons_self
    have hb_mem := hb b (List.mem_cons_of_mem a List.mem_cons_self)
    have hrest : ∀ x ∈ b :: rest, 1 ≤ x ∧ x < d := fun x hx ↦ hb x (List.mem_cons_of_mem a hx)
    by_cases hab : a < b
    · have hnv' : noValley (b :: rest) := by
        cases rest with
        | nil => trivial
        | cons c rest' => exact hnv.2
      have ih := length_le_two_mul_of_noValley d (b :: rest) hrest hnv'
      change (b :: rest).length + 1 ≤ (d - a) + d
      omega
    · have hba : b ≤ a := not_lt.mp hab
      have hdec := isStrictDec_of_noValley_of_ge a b rest hba hnv
      have hlen := length_le_head_of_isStrictDec b rest (fun x hx ↦ (hrest x hx).1) hdec
      change (b :: rest).length + 1 ≤ (d - a) + d
      omega

private def isAlt : List (Bool × ℕ) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.1 ≠ q.1 ∧ isAlt (q :: rest)

private theorem isAlt_append_right :
    ∀ (pre suf : List (Bool × ℕ)), isAlt (pre ++ suf) → isAlt suf
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: q :: rest, suf, h => isAlt_append_right (q :: rest) suf h.2

private def isReducedWord (d : ℕ) (w : List (Bool × ℕ)) : Prop :=
  (∀ p ∈ w, 1 ≤ p.2 ∧ p.2 < d) ∧
  isAlt w ∧
  noValley (w.map Prod.snd)

private def boundedWords (d : ℕ) : ℕ → Finset (List (Bool × ℕ))
  | 0 => {[]}
  | L + 1 =>
    boundedWords d L ∪
      ((Finset.univ : Finset Bool) ×ˢ Finset.range d).biUnion fun p ↦
        (boundedWords d L).image (fun w ↦ p :: w)

private theorem mem_boundedWords (d : ℕ) :
    ∀ (w : List (Bool × ℕ)) (L : ℕ), w.length ≤ L → (∀ p ∈ w, p.2 < d) →
      w ∈ boundedWords d L
  | [], 0, _, _ => Finset.mem_singleton_self []
  | [], L + 1, _, _ =>
    Finset.mem_union_left _ (mem_boundedWords d [] L (Nat.zero_le L) (fun _ h ↦ nomatch h))
  | p :: w, 0, hlen, _ => by simp at hlen
  | p :: w, L + 1, hlen, hlt => by
    refine Finset.mem_union_right _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_product.mpr ⟨Finset.mem_univ p.1,
      Finset.mem_range.mpr (hlt p List.mem_cons_self)⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨w, mem_boundedWords d w L (Nat.le_of_succ_le_succ hlen)
      (fun q hq ↦ hlt q (List.mem_cons_of_mem p hq)), rfl⟩

private theorem finite_isReducedWord (d : ℕ) :
    Set.Finite { w : List (Bool × ℕ) | isReducedWord d w } := by
  refine (boundedWords d (2 * d)).finite_toSet.subset fun w hw ↦ ?_
  have hlen : w.length ≤ 2 * d := by
    have hmap := length_le_two_mul_of_noValley d (w.map Prod.snd)
      (fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact hw.1 p hp)
      hw.2.2
    cases hw_eq : w with
    | nil => simp
    | cons p rest =>
      rw [hw_eq, List.map_cons] at hmap
      have hp := hw.1 p (hw_eq ▸ List.mem_cons_self)
      simp only [List.length_cons, List.length_map] at hmap ⊢
      omega
  exact mem_boundedWords d w (2 * d) hlen (fun p hp ↦ (hw.1 p hp).2)

private def wordWeight (w : List (Bool × ℕ)) : ℕ :=
  (w.map Prod.snd).sum

private def evalRun (b : Bool) (n : ℕ) : B.Alg :=
  if b then B.fwd ^ n else B.bwd ^ n

private def evalWord (B : BoundedSystem.{u}) : List (Bool × ℕ) → B.Alg
  | [] => 1
  | (b, n) :: rest => B.evalRun b n * evalWord B rest

private theorem evalWord_nil : evalWord B [] = 1 := rfl

private theorem evalWord_cons (b : Bool) (n : ℕ) (rest : List (Bool × ℕ)) :
    evalWord B ((b, n) :: rest) = B.evalRun b n * evalWord B rest := rfl

private theorem evalWord_append (w₁ w₂ : List (Bool × ℕ)) :
    evalWord B (w₁ ++ w₂) = evalWord B w₁ * evalWord B w₂ := by
  induction w₁ with
  | nil => rw [List.nil_append, evalWord_nil, one_mul]
  | cons p rest ih =>
    rcases p with ⟨b, n⟩
    rw [List.cons_append, evalWord_cons, evalWord_cons, ih, mul_assoc]

private theorem evalRun_zero (b : Bool) : B.evalRun b 0 = 1 := by
  cases b <;> simp [evalRun]

private theorem evalRun_add (b : Bool) (m n : ℕ) :
    B.evalRun b (m + n) = B.evalRun b m * B.evalRun b n := by
  cases b <;> simp [evalRun, pow_add]

private theorem evalRun_eq_zero_of_causalDepth_le (b : Bool) {n : ℕ} (hn : B.causalDepth ≤ n) :
    B.evalRun b n = 0 := by
  cases b
  · change B.bwd ^ n = 0
    have h := congrArg star B.fwd_pow_causalDepth
    rw [star_pow, star_fwd, star_zero B.Alg] at h
    rw [← Nat.add_sub_of_le hn, pow_add, h, zero_mul]
  · change B.fwd ^ n = 0
    rw [← Nat.add_sub_of_le hn, pow_add, B.fwd_pow_causalDepth, zero_mul]

private theorem evalRun_valley (b : Bool) {a k c : ℕ} (ha : k ≤ a) (hc : k ≤ c) :
    B.evalRun b a * B.evalRun (!b) k * B.evalRun b c =
      ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.evalRun b (a + c - k) := by
  have hlen : (a - k) + k + (c - k) = a + c - k := by omega
  cases b
  · change B.bwd ^ a * B.fwd ^ k * B.bwd ^ c =
      ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.bwd ^ (a + c - k)
    calc
      B.bwd ^ a * B.fwd ^ k * B.bwd ^ c
        = (B.bwd ^ (a - k) * B.bwd ^ k) * B.fwd ^ k * (B.bwd ^ k * B.bwd ^ (c - k)) := by
            rw [← pow_add, ← pow_add, Nat.sub_add_cancel ha, Nat.add_sub_of_le hc]
      _ = B.bwd ^ (a - k) * (B.bwd ^ k * B.fwd ^ k * B.bwd ^ k) * B.bwd ^ (c - k) := by
            simp only [mul_assoc]
      _ = B.bwd ^ (a - k) * (((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.bwd ^ k) * B.bwd ^ (c - k) := by
            rw [B.bwd_pow_mul_fwd_pow_mul_bwd_pow k]
      _ = ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) •
            (B.bwd ^ (a - k) * B.bwd ^ k * B.bwd ^ (c - k)) := by
            rw [mul_smul_comm, smul_mul_assoc]
      _ = ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.bwd ^ (a + c - k) := by
            rw [← pow_add, ← pow_add, hlen]
  · change B.fwd ^ a * B.bwd ^ k * B.fwd ^ c =
      ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ (a + c - k)
    have hpi : B.fwd ^ k * B.bwd ^ k * B.fwd ^ k =
        ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ k := by
      have h := B.power_scaled_partial_isometry k
      rw [star_pow, star_fwd] at h
      exact h
    calc
      B.fwd ^ a * B.bwd ^ k * B.fwd ^ c
        = (B.fwd ^ (a - k) * B.fwd ^ k) * B.bwd ^ k * (B.fwd ^ k * B.fwd ^ (c - k)) := by
            rw [← pow_add, ← pow_add, Nat.sub_add_cancel ha, Nat.add_sub_of_le hc]
      _ = B.fwd ^ (a - k) * (B.fwd ^ k * B.bwd ^ k * B.fwd ^ k) * B.fwd ^ (c - k) := by
            simp only [mul_assoc]
      _ = B.fwd ^ (a - k) * (((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ k) * B.fwd ^ (c - k) := by
            rw [hpi]
      _ = ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) •
            (B.fwd ^ (a - k) * B.fwd ^ k * B.fwd ^ (c - k)) := by
            rw [mul_smul_comm, smul_mul_assoc]
      _ = ((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • B.fwd ^ (a + c - k) := by
            rw [← pow_add, ← pow_add, hlen]

private theorem exists_split_of_not_isAlt :
    ∀ (w : List (Bool × ℕ)), ¬ isAlt w →
      ∃ pre b n₁ n₂ suf, w = pre ++ (b, n₁) :: (b, n₂) :: suf
  | [], h => absurd trivial h
  | [_], h => absurd trivial h
  | (b₁, n₁) :: (b₂, n₂) :: rest, h => by
    by_cases heq : b₁ = b₂
    · subst heq
      exact ⟨[], b₁, n₁, n₂, rest, rfl⟩
    · have h' : ¬ isAlt ((b₂, n₂) :: rest) := fun hc ↦ h ⟨heq, hc⟩
      rcases exists_split_of_not_isAlt ((b₂, n₂) :: rest) h' with ⟨pre, b, m₁, m₂, suf, hsplit⟩
      exact ⟨(b₁, n₁) :: pre, b, m₁, m₂, suf, by rw [List.cons_append, ← hsplit]⟩

private theorem exists_split_of_not_noValley :
    ∀ (w : List (Bool × ℕ)), ¬ noValley (w.map Prod.snd) →
      ∃ pre p₁ p₂ p₃ suf, w = pre ++ p₁ :: p₂ :: p₃ :: suf ∧ p₂.2 ≤ p₁.2 ∧ p₂.2 ≤ p₃.2
  | [], h => absurd trivial h
  | [_], h => absurd trivial h
  | [_, _], h => absurd trivial h
  | p₁ :: p₂ :: p₃ :: rest, h => by
    by_cases hval : p₂.2 ≤ p₁.2 ∧ p₂.2 ≤ p₃.2
    · exact ⟨[], p₁, p₂, p₃, rest, rfl, hval.1, hval.2⟩
    · have hstep : p₁.2 < p₂.2 ∨ p₃.2 < p₂.2 := by omega
      have h' : ¬ noValley ((p₂ :: p₃ :: rest).map Prod.snd) := fun hnv ↦ h ⟨hstep, hnv⟩
      rcases exists_split_of_not_noValley (p₂ :: p₃ :: rest) h' with
        ⟨pre, q₁, q₂, q₃, suf, hsplit, hle1, hle2⟩
      exact ⟨p₁ :: pre, q₁, q₂, q₃, suf, by rw [List.cons_append, ← hsplit], hle1, hle2⟩

private theorem evalWord_reduces :
    ∀ (M : ℕ) (w : List (Bool × ℕ)), 2 * wordWeight w + w.length ≤ M →
      ∃ (c : ℂ) (w' : List (Bool × ℕ)), isReducedWord B.causalDepth w' ∧
        evalWord B w = c • evalWord B w' := by
  intro M
  induction M with
  | zero =>
    intro w hM
    have hlen : w.length = 0 := by omega
    have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw
    exact ⟨1, [], ⟨(fun _ h ↦ nomatch h), trivial, trivial⟩, (one_smul ℂ _).symm⟩
  | succ M ih =>
    intro w hM
    by_cases hzero : ∃ p ∈ w, p.2 = 0
    · rcases hzero with ⟨⟨b, n⟩, hmem, hn0⟩
      dsimp only at hn0; subst hn0
      rcases List.append_of_mem hmem with ⟨pre, suf, rfl⟩
      have hmeasure : 2 * wordWeight (pre ++ suf) + (pre ++ suf).length ≤ M := by
        simp only [wordWeight, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          List.length_append, List.length_cons] at hM ⊢
        omega
      rcases ih (pre ++ suf) hmeasure with ⟨c, w', hred, heq⟩
      refine ⟨c, w', hred, ?_⟩
      rw [B.evalWord_append, evalWord_cons, B.evalRun_zero, one_mul, ← B.evalWord_append, heq]
    · by_cases hbig : ∃ p ∈ w, B.causalDepth ≤ p.2
      · rcases hbig with ⟨⟨b, n⟩, hmem, hge⟩
        dsimp only at hge
        rcases List.append_of_mem hmem with ⟨pre, suf, rfl⟩
        refine ⟨0, [], ⟨(fun _ h ↦ nomatch h), trivial, trivial⟩, ?_⟩
        rw [B.evalWord_append, evalWord_cons, B.evalRun_eq_zero_of_causalDepth_le b hge,
          zero_mul, mul_zero, zero_smul]
      · by_cases hch : isAlt w
        · by_cases hnv : noValley (w.map Prod.snd)
          · refine ⟨1, w, ⟨fun p hp ↦ ?_, hch, hnv⟩, (one_smul ℂ _).symm⟩
            have h1 : p.2 ≠ 0 := fun h0 ↦ hzero ⟨p, hp, h0⟩
            have h2 : ¬ B.causalDepth ≤ p.2 := fun hge ↦ hbig ⟨p, hp, hge⟩
            omega
          · rcases exists_split_of_not_noValley w hnv with
              ⟨pre, ⟨b₁, a⟩, ⟨b₂, k⟩, ⟨b₃, c⟩, suf, rfl, hka, hkc⟩
            dsimp only at hka hkc
            have hsub : isAlt ((b₁, a) :: (b₂, k) :: (b₃, c) :: suf) :=
              isAlt_append_right pre _ hch
            have hne12 : b₁ ≠ b₂ := hsub.1
            have hne23 : b₂ ≠ b₃ := hsub.2.1
            have hb2 : b₂ = !b₁ := by revert hne12; cases b₁ <;> cases b₂ <;> decide
            have hb3 : b₃ = b₁ := by
              revert hne12 hne23; cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
            subst b₂; subst b₃
            have hk_pos : 1 ≤ k := by
              have hk0 : k ≠ 0 := fun h0 ↦
                hzero ⟨(!b₁, k),
                  List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), h0⟩
              omega
            let w1 : List (Bool × ℕ) := pre ++ (b₁, a + c - k) :: suf
            have hmeasure : 2 * wordWeight w1 + w1.length ≤ M := by
              simp only [w1, wordWeight, List.map_append, List.map_cons, List.sum_append,
                List.sum_cons, List.length_append, List.length_cons] at hM ⊢
              omega
            rcases ih w1 hmeasure with ⟨s, w', hred, heq⟩
            refine ⟨((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) * s, w', hred, ?_⟩
            rw [B.evalWord_append, evalWord_cons, evalWord_cons, evalWord_cons,
              ← mul_assoc (B.evalRun b₁ a), ← mul_assoc (B.evalRun b₁ a * B.evalRun (!b₁) k),
              B.evalRun_valley b₁ hka hkc, smul_mul_assoc, mul_smul_comm, mul_smul,
              ← evalWord_cons, ← B.evalWord_append]
            exact congrArg (((‖B.fwd ^ k‖ ^ 2 : ℝ) : ℂ) • ·) heq
        · rcases exists_split_of_not_isAlt w hch with ⟨pre, b, n₁, n₂, suf, rfl⟩
          let w1 : List (Bool × ℕ) := pre ++ (b, n₁ + n₂) :: suf
          have hmeasure : 2 * wordWeight w1 + w1.length ≤ M := by
            simp only [w1, wordWeight, List.map_append, List.map_cons, List.sum_append,
              List.sum_cons, List.length_append, List.length_cons] at hM ⊢
            omega
          rcases ih w1 hmeasure with ⟨c, w', hred, heq⟩
          refine ⟨c, w', hred, ?_⟩
          rw [B.evalWord_append, evalWord_cons, evalWord_cons, ← mul_assoc (B.evalRun b n₁),
            ← B.evalRun_add, ← evalWord_cons, ← B.evalWord_append, heq]

private theorem star_evalWord (w : List (Bool × ℕ)) :
    star (evalWord B w) = evalWord B (w.reverse.map fun p ↦ (!p.1, p.2)) := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons p rest ih =>
    rcases p with ⟨b, n⟩
    rw [evalWord_cons, star_mul, ih, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, B.evalWord_append, evalWord_cons, evalWord_nil, mul_one]
    congr 1
    cases b <;> simp [evalRun, star_pow, star_fwd, star_bwd]

/-- Every `BoundedSystem` is finite-dimensional over `ℂ`, forced by nilpotency at `B.causalDepth`,
`power_scaled_partial_isometry`, and `generated`. -/
theorem finiteDimensional_alg : FiniteDimensional ℂ B.Alg := by
  let Sset : Set B.Alg := (evalWord B) '' { w : List (Bool × ℕ) | isReducedWord B.causalDepth w }
  let M : Submodule ℂ B.Alg := Submodule.span ℂ Sset
  have hmem_word : ∀ w : List (Bool × ℕ), evalWord B w ∈ M := by
    intro w
    rcases B.evalWord_reduces (2 * wordWeight w + w.length) w le_rfl with ⟨c, w', hred, heq⟩
    rw [heq]
    exact M.smul_mem c (Submodule.subset_span ⟨w', hred, rfl⟩)
  have hSset_fin : Sset.Finite := (finite_isReducedWord B.causalDepth).image (evalWord B)
  have hM_fin : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ hSset_fin
  have hM_mul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨w₁, _, rfl⟩ b hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨w₂, _, rfl⟩
        rw [← B.evalWord_append]
        exact hmem_word (w₁ ++ w₂)
      · rw [mul_zero]; exact M.zero_mem
      · intro x y _ _ hx hy; rw [mul_add]; exact M.add_mem hx hy
      · intro c x _ hx; rw [mul_smul_comm]; exact M.smul_mem c hx
    · intro b _; rw [zero_mul]; exact M.zero_mem
    · intro x y _ _ hx hy b hb; rw [add_mul]; exact M.add_mem (hx b hb) (hy b hb)
    · intro c x _ hx b hb; rw [smul_mul_assoc]; exact M.smul_mem c (hx b hb)
  have hM_star : ∀ a ∈ M, star a ∈ M := by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨w, _, rfl⟩
      rw [B.star_evalWord]
      exact hmem_word _
    · rw [star_zero B.Alg]; exact M.zero_mem
    · intro x y _ _ hx hy; rw [star_add]; exact M.add_mem hx hy
    · intro c x _ hx; rw [star_smul]; exact M.smul_mem (star c) hx
  let A : StarSubalgebra ℂ B.Alg :=
    { carrier := M
      mul_mem' := fun ha hb ↦ hM_mul _ ha _ hb
      one_mem' := by simpa [evalWord_nil] using hmem_word []
      add_mem' := fun ha hb ↦ M.add_mem ha hb
      zero_mem' := M.zero_mem
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem c (by simpa [evalWord_nil] using hmem_word [])
      star_mem' := fun ha ↦ hM_star _ ha }
  have hfwd_mem : B.fwd ∈ A := by
    have h1 : evalWord B [(true, 1)] = B.fwd := by
      rw [evalWord_cons, evalWord_nil, mul_one]
      simp [evalRun]
    rw [← h1]
    exact hmem_word [(true, 1)]
  have hle_adjoin : StarAlgebra.adjoin ℂ ({B.fwd} : Set B.Alg) ≤ A :=
    StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr hfwd_mem)
  have hclosed : IsClosed (A : Set B.Alg) :=
    Submodule.isClosed_of_finiteDimensional M
  have htop : M = ⊤ := top_unique fun x _ ↦ by
    have hmem : x ∈ StarAlgebra.elemental ℂ B.fwd := by rw [B.generated]; trivial
    exact StarSubalgebra.topologicalClosure_minimal hle_adjoin hclosed hmem
  exact Module.Finite.equiv ((LinearEquiv.ofEq M ⊤ htop).trans Submodule.topEquiv)

instance instFiniteDimensionalAlg : FiniteDimensional ℂ B.Alg :=
  B.finiteDimensional_alg

end BoundedSystem
