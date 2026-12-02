module

public import BoundedSystem.GNS
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
This module constructs the canonical tracial state and propagator-dressed states for any
`BoundedSystem` `B`:

- Normalized, faithful, tracial, Klein-4-invariant canonical state `B.canonicalTracialState` and
  its underlying positive linear functional `B.tracial`, derived directly from the left-regular
  trace via `finiteDimensional_alg`.
- Propagator Gram element `B.propagatorGram = K * Kᴴ` and its inverse
  `B.propagatorGramInv = (1 - B.fwd)ᴴ * (1 - B.fwd)`.
- Normalized, faithful propagator-dressed state `B.propagatorState` and its `flipAut`-invariant
  symmetrization `B.symPropagatorState`; `B.propagatorState` is tracial iff `B.fwd = 0`.
- Vanishing of odd powers of `B.fwd`, `B.symGen`, and `B.fluxGen` in `B.tracial`, and GNS rank lower
  bounds `B.causalDepth ≤ Module.rank ℂ B.tracial.GNS`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

/-- For any `ℂ`-linear functional `f` on a `StarOrderedRing` `A`, nonnegativity on elements of the
form `star s * s` suffices for monotonicity. -/
theorem monotone_of_nonneg_star_mul_self {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Module ℂ A] (f : A →ₗ[ℂ] ℂ)
    (hpos : ∀ s : A, (0 : ℂ) ≤ f (star s * s)) : Monotone f := by
  intro x y hxy
  rw [StarOrderedRing.le_iff] at hxy
  rcases hxy with ⟨p, hp, rfl⟩
  rw [map_add]
  refine le_add_of_nonneg_right ?_
  induction hp using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    exact hpos s
  | zero =>
    rw [map_zero]
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact add_nonneg ihu ihv

private theorem inv_pos_complex_mul_nonneg {c z : ℂ} (hc : (0 : ℂ) ≤ c) (hz : (0 : ℂ) ≤ z) :
    (0 : ℂ) ≤ c⁻¹ * z := by
  rw [Complex.le_def] at hc hz ⊢
  rcases hc with ⟨hcre, hcim⟩
  rcases hz with ⟨hzre, hzim⟩
  have hcim0 : c.im = 0 := by simpa using hcim.symm
  have hzim0 : z.im = 0 := by simpa using hzim.symm
  have hceq : c = (c.re : ℂ) := Complex.ext rfl hcim0
  have hzeq : z = (z.re : ℂ) := Complex.ext rfl hzim0
  rw [hceq, hzeq, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact ⟨by simpa using mul_nonneg (inv_nonneg.mpr hcre) hzre, by simp⟩

namespace BoundedSystem

/-- A normalized, faithful, tracial, `flipAut`-invariant state on a bounded system `B`. -/
structure FaithfulTracialState (B : BoundedSystem.{u}) where
  /-- Underlying positive linear functional. -/
  toPosMap : B.Alg →ₚ[ℂ] ℂ
  /-- Normalization `τ 1 = 1`. -/
  map_one : toPosMap 1 = 1
  /-- Traciality `τ (x * y) = τ (y * x)`. -/
  tracial : ∀ x y : B.Alg, toPosMap (x * y) = toPosMap (y * x)
  /-- Faithfulness `τ (star x * x) = 0 → x = 0`. -/
  faithful : IsFaithful toPosMap
  /-- Strict `T`-invariance `τ (B.flipAut x) = τ x`. -/
  flipAut_inv : ∀ x : B.Alg, toPosMap (B.flipAut x) = toPosMap x
  /-- Strict `C`-invariance `τ (B.signAut x) = τ x`. -/
  signAut_inv : ∀ x : B.Alg, toPosMap (B.signAut x) = toPosMap x

variable (B : BoundedSystem.{u})

/-- Canonical normalized left-regular trace on any `BoundedSystem` `B`. -/
noncomputable def canonicalTracialState : B.FaithfulTracialState := by
  have hdim_pos : 0 < Module.finrank ℂ B.Alg := Module.finrank_pos
  have hdim_ne : (Module.finrank ℂ B.Alg : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hdim_pos.ne'
  have hdim_nn : (0 : ℂ) ≤ (Module.finrank ℂ B.Alg : ℂ) := by
    rw [Complex.le_def]
    exact ⟨Nat.cast_nonneg _, by simp⟩
  let b := Module.Free.chooseBasis ℂ B.Alg
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℂ B.Alg) = Module.finrank ℂ B.Alg :=
    (Module.finrank_eq_card_chooseBasisIndex ℂ B.Alg).symm
  have hmem_spec : ∀ (a : B.Alg) (μ : ℂ),
      μ ∈ (Algebra.lmul ℂ B.Alg a).charpoly.roots → μ ∈ spectrum ℂ a := by
    intro a μ hμ
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    let f : Module.End ℂ B.Alg := Algebra.lmul ℂ B.Alg a
    have hroot : f.charpoly.IsRoot μ := (Polynomial.mem_roots f.charpoly_monic.ne_zero).mp hμ
    let M := LinearMap.toMatrix b b f
    have hchar_eq : f.charpoly = M.charpoly := rfl
    have hdet0 : (Matrix.scalar (Module.Free.ChooseBasisIndex ℂ B.Alg) μ - M).det = 0 := by
      have hev := hroot
      rw [Polynomial.IsRoot, hchar_eq, Matrix.eval_charpoly] at hev
      exact hev
    have hmat_u : Matrix.scalar (Module.Free.ChooseBasisIndex ℂ B.Alg) μ - M =
        LinearMap.toMatrix b b (Algebra.lmul ℂ B.Alg (u : B.Alg)) := by
      have hlm : Algebra.lmul ℂ B.Alg (u : B.Alg) = μ • (1 : Module.End ℂ B.Alg) - f := by
        rw [hu, Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one]
      rw [hlm, map_sub, map_smul, LinearMap.toMatrix_one]
      congr 1
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    have hunit_f : IsUnit (Algebra.lmul ℂ B.Alg (u : B.Alg)) :=
      (Units.isUnit u).map (Algebra.lmul ℂ B.Alg).toRingHom
    have hunit_M : IsUnit (LinearMap.toMatrix b b (Algebra.lmul ℂ B.Alg (u : B.Alg))) :=
      hunit_f.map (LinearMap.toMatrixAlgEquiv b).toRingHom
    have hdet_u : IsUnit (LinearMap.toMatrix b b (Algebra.lmul ℂ B.Alg (u : B.Alg))).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit_M
    rw [← hmat_u, hdet0] at hdet_u
    exact not_isUnit_zero hdet_u
  have htrace_eq_roots : ∀ f : Module.End ℂ B.Alg,
      LinearMap.trace ℂ B.Alg f = f.charpoly.roots.sum := by
    intro f
    let M := LinearMap.toMatrix b b f
    have hsplit : f.charpoly.Splits := IsAlgClosed.splits f.charpoly
    have htr : LinearMap.trace ℂ B.Alg f =
        -f.charpoly.coeff (Fintype.card (Module.Free.ChooseBasisIndex ℂ B.Alg) - 1) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b f]
      exact Matrix.trace_eq_neg_charpoly_coeff M
    have hdeg : f.charpoly.natDegree = Fintype.card (Module.Free.ChooseBasisIndex ℂ B.Alg) := by
      change M.charpoly.natDegree = _
      exact Matrix.charpoly_natDegree_eq_dim M
    have hcard_roots : f.charpoly.roots.card =
        Fintype.card (Module.Free.ChooseBasisIndex ℂ B.Alg) := by
      rw [← hdeg, Polynomial.Splits.natDegree_eq_card_roots hsplit]
    have hcoeff_prod : ∀ s : Multiset ℂ,
        let P := (s.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod
        P.Monic ∧ P.natDegree = s.card ∧ (0 < s.card → P.coeff (s.card - 1) = -s.sum) := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        refine ⟨by simp, by simp, fun h ↦ by simp at h⟩
      | cons r s ih =>
        rcases ih with ⟨hmon, hdeg_s, hcoeff_s⟩
        set P := (s.map fun z : ℂ ↦ Polynomial.X - Polynomial.C z).prod
        have hP' : ((r ::ₘ s).map fun z : ℂ ↦ Polynomial.X - Polynomial.C z).prod =
            (Polynomial.X - Polynomial.C r) * P := by
          rw [Multiset.map_cons, Multiset.prod_cons]
        have hmon' : ((Polynomial.X - Polynomial.C r) * P).Monic :=
          (Polynomial.monic_X_sub_C r).mul hmon
        have hdeg' : ((Polynomial.X - Polynomial.C r) * P).natDegree = s.card + 1 := by
          rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C r) hmon,
            Polynomial.natDegree_X_sub_C, hdeg_s, add_comm]
        refine ⟨hP' ▸ hmon', by rw [hP', hdeg', Multiset.card_cons], fun _ ↦ ?_⟩
        rw [hP', Multiset.card_cons, Nat.add_sub_cancel, Multiset.sum_cons, sub_mul,
          Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases hs0 : s.card = 0
        · have hs_empty : s = 0 := Multiset.card_eq_zero.mp hs0
          subst hs_empty
          simp [P]
        · have hs_pos : 0 < s.card := Nat.pos_of_ne_zero hs0
          have hlead : P.coeff s.card = 1 := by
            rw [← hdeg_s]
            exact hmon.leadingCoeff
          have hX : (Polynomial.X * P).coeff s.card = P.coeff (s.card - 1) := by
            cases hsc : s.card with
            | zero => exact absurd hsc hs0
            | succ k => simp [Polynomial.coeff_X_mul]
          rw [hX, hlead, mul_one, hcoeff_s hs_pos]
          ring
    have hprod : f.charpoly =
        (f.charpoly.roots.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod :=
      Polynomial.Splits.eq_prod_roots_of_monic hsplit f.charpoly_monic
    have hpos_roots : 0 < f.charpoly.roots.card := by rw [hcard_roots, hcard]; exact hdim_pos
    have hcoeff := (hcoeff_prod f.charpoly.roots).2.2 hpos_roots
    rw [← hprod] at hcoeff
    rw [htr, ← hcard_roots, hcoeff, neg_neg]
  have htr_nn : ∀ a : B.Alg,
      (0 : ℂ) ≤ LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (star a * a)) := by
    intro a
    rw [htrace_eq_roots]
    refine Multiset.sum_nonneg fun μ hμ ↦ ?_
    exact spectrum_nonneg_of_nonneg (star_mul_self_nonneg a) (hmem_spec (star a * a) μ hμ)
  have htr_faith : ∀ a : B.Alg,
      LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (star a * a)) = 0 → a = 0 := by
    intro a h0
    let x : B.Alg := star a * a
    let f : Module.End ℂ B.Alg := Algebra.lmul ℂ B.Alg x
    have hsplit : f.charpoly.Splits := IsAlgClosed.splits f.charpoly
    have hroots_nn : ∀ μ ∈ f.charpoly.roots, (0 : ℂ) ≤ μ := fun μ hμ ↦
      spectrum_nonneg_of_nonneg (star_mul_self_nonneg a) (hmem_spec x μ hμ)
    have hsum0 : f.charpoly.roots.sum = 0 := by rw [← htrace_eq_roots f]; exact h0
    have hre_sum_eq : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons z s ih => simp [ih]
    have hms_zero : ∀ s : Multiset ℝ, (∀ r ∈ s, (0 : ℝ) ≤ r) → s.sum = 0 →
        ∀ r ∈ s, r = 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _ _ _ h; exact nomatch h
      | cons r s ih =>
        intro hnn hs
        rw [Multiset.sum_cons] at hs
        have hr0 : 0 ≤ r := hnn r (Multiset.mem_cons_self r s)
        have hs0 : 0 ≤ s.sum := Multiset.sum_nonneg fun y hy ↦
          hnn y (Multiset.mem_cons_of_mem hy)
        have hreq : r = 0 := by linarith
        have hseq : s.sum = 0 := by linarith
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hys
        · exact hreq
        · exact ih (fun z hz ↦ hnn z (Multiset.mem_cons_of_mem hz)) hseq y hys
    have hall0 : ∀ μ ∈ f.charpoly.roots, μ = 0 := by
      intro μ hμ
      have hre_sum : (f.charpoly.roots.map Complex.re).sum = 0 := by
        rw [← hre_sum_eq, hsum0, Complex.zero_re]
      have hre_nn : ∀ r ∈ f.charpoly.roots.map Complex.re, (0 : ℝ) ≤ r := by
        intro r hr
        rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
        exact (Complex.le_def.mp (hroots_nn z hz)).1
      have hμre : μ.re = 0 :=
        hms_zero _ hre_nn hre_sum μ.re (Multiset.mem_map_of_mem _ hμ)
      have hμim : μ.im = 0 := (Complex.le_def.mp (hroots_nn μ hμ)).2.symm
      exact Complex.ext hμre hμim
    have hchar : f.charpoly = Polynomial.X ^ f.charpoly.natDegree := by
      conv_lhs => rw [Polynomial.Splits.eq_prod_roots_of_monic hsplit f.charpoly_monic]
      have hmap : f.charpoly.roots.map (fun r : ℂ ↦ Polynomial.X - Polynomial.C r) =
          Multiset.replicate f.charpoly.roots.card Polynomial.X := by
        refine Multiset.eq_replicate.mpr ⟨by simp, fun p hp ↦ ?_⟩
        rcases Multiset.mem_map.mp hp with ⟨r, hr, rfl⟩
        rw [hall0 r hr, map_zero, sub_zero]
      rw [hmap, Multiset.prod_replicate, Polynomial.Splits.natDegree_eq_card_roots hsplit]
    have hnil_f : f ^ f.charpoly.natDegree = 0 := by
      have hch := LinearMap.aeval_self_charpoly f
      rw [hchar, map_pow, Polynomial.aeval_X] at hch
      exact hch
    have hnil_x : x ^ f.charpoly.natDegree = 0 := by
      have hpow : ∀ n : ℕ, (f ^ n) (1 : B.Alg) = x ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
          rfl
      have h1 := congrArg (fun g : Module.End ℂ B.Alg ↦ g 1) hnil_f
      rw [hpow, LinearMap.zero_apply] at h1
      exact h1
    have hx_sa : IsSelfAdjoint x := by
      change star (star a * a) = star a * a
      rw [star_mul, star_star]
    have hx0 : x = 0 := by
      have hnorm_pow : ∀ k : ℕ, ‖x ^ (2 ^ k)‖ = ‖x‖ ^ (2 ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hsq : x ^ (2 ^ (k + 1)) = star (x ^ (2 ^ k)) * x ^ (2 ^ k) := by
            rw [pow_succ, pow_mul, sq, (hx_sa.pow (2 ^ k)).star_eq]
          rw [hsq, CStarRing.norm_star_mul_self, ih, pow_succ, pow_mul, sq]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, f.charpoly.natDegree ≤ 2 ^ k :=
        ⟨f.charpoly.natDegree, le_of_lt Nat.lt_two_pow_self⟩
      have hx_pow0 : x ^ (2 ^ k) = 0 := by
        rw [← Nat.add_sub_of_le hk, pow_add, hnil_x, zero_mul]
      have hnk : ‖x‖ ^ (2 ^ k) = 0 := by rw [← hnorm_pow k, hx_pow0, norm_zero]
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnk)
    have ha2 : ‖a‖ * ‖a‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self]
      change ‖x‖ = 0
      rw [hx0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp ha2)
  have htr_aut : ∀ (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (a : B.Alg),
      LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (Φ a)) =
        LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg a) := by
    intro Φ a
    let e : B.Alg →ₗ[ℂ] B.Alg := Φ.toAlgEquiv.toLinearEquiv.toLinearMap
    let eInv : B.Alg →ₗ[ℂ] B.Alg := Φ.symm.toAlgEquiv.toLinearEquiv.toLinearMap
    have hconj : Algebra.lmul ℂ B.Alg (Φ a) = e * (Algebra.lmul ℂ B.Alg a * eInv) := by
      ext x
      change Φ a * x = Φ (a * Φ.symm x)
      rw [map_mul, Φ.apply_symm_apply]
    have hcomp : eInv * e = 1 := by
      ext x
      exact Φ.symm_apply_apply x
    rw [hconj, LinearMap.trace_mul_comm, mul_assoc, hcomp, mul_one]
  let trLin : B.Alg →ₗ[ℂ] ℂ :=
    ((Module.finrank ℂ B.Alg : ℂ)⁻¹) •
      ((LinearMap.trace ℂ B.Alg).comp (Algebra.lmul ℂ B.Alg).toLinearMap)
  let trPos : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap := trLin
      monotone' := monotone_of_nonneg_star_mul_self trLin fun s ↦ by
        change (0 : ℂ) ≤ (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
          LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (star s * s))
        exact inv_pos_complex_mul_nonneg hdim_nn (htr_nn s) }
  refine
    { toPosMap := trPos
      map_one := ?_
      tracial := ?_
      faithful := ?_
      flipAut_inv := ?_
      signAut_inv := ?_ }
  · change (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
      LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (1 : B.Alg)) = 1
    rw [map_one, LinearMap.trace_one, inv_mul_cancel₀ hdim_ne]
  · intro x y
    change (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
        LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (x * y)) =
      (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
        LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (y * x))
    rw [map_mul (Algebra.lmul ℂ B.Alg), map_mul (Algebra.lmul ℂ B.Alg), LinearMap.trace_mul_comm]
  · intro a ha
    change (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
      LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (star a * a)) = 0 at ha
    exact htr_faith a ((mul_eq_zero.mp ha).resolve_left (inv_ne_zero hdim_ne))
  · intro x
    change (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
        LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (B.flipAut x)) =
      (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
        LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg x)
    rw [htr_aut B.flipAut x]
  · intro x
    change (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
        LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg (B.signAut x)) =
      (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
        LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg x)
    rw [htr_aut B.signAut x]

/-- Canonical normalized faithful tracial state `B.tracial : B.Alg →ₚ[ℂ] ℂ`. -/
noncomputable def tracial : B.Alg →ₚ[ℂ] ℂ :=
  B.canonicalTracialState.toPosMap

@[simp]
theorem tracial_one : B.tracial 1 = 1 :=
  B.canonicalTracialState.map_one

theorem tracial_mul_comm (x y : B.Alg) : B.tracial (x * y) = B.tracial (y * x) :=
  B.canonicalTracialState.tracial x y

theorem tracial_faithful : IsFaithful B.tracial :=
  B.canonicalTracialState.faithful

@[simp]
theorem tracial_flipAut (x : B.Alg) : B.tracial (B.flipAut x) = B.tracial x :=
  B.canonicalTracialState.flipAut_inv x

@[simp]
theorem tracial_signAut (x : B.Alg) : B.tracial (B.signAut x) = B.tracial x :=
  B.canonicalTracialState.signAut_inv x

theorem tracial_eq_zero_of_mul_eq_zero {a : B.Alg}
    (h : ∀ x : B.Alg, B.tracial (a * x) = 0) : a = 0 := by
  apply B.tracial_faithful a
  rw [B.tracial_mul_comm]
  exact h (star a)

/-- Every nilpotent observable in `B.Alg` has trace `0` in `B.tracial`. -/
theorem tracial_eq_zero_of_pow_eq_zero {a : B.Alg} {m : ℕ} (hm : a ^ m = 0) :
    B.tracial a = 0 := by
  change (Module.finrank ℂ B.Alg : ℂ)⁻¹ *
    LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg a) = 0
  have hnil : IsNilpotent (Algebra.lmul ℂ B.Alg a) := by
    refine ⟨m, ?_⟩
    rw [← map_pow, hm, map_zero]
  have htr : LinearMap.trace ℂ B.Alg (Algebra.lmul ℂ B.Alg a) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [htr, mul_zero]

/-- Propagator Gram element `K * Kᴴ`, where `K = B.fwdPropagator 1`. -/
noncomputable def propagatorGram : B.Alg :=
  B.fwdPropagator 1 * star (B.fwdPropagator 1)

/-- Two-sided inverse `(1 - B.fwd)ᴴ * (1 - B.fwd)` of `B.propagatorGram`. -/
noncomputable def propagatorGramInv : B.Alg :=
  star (1 - B.fwd) * (1 - B.fwd)

theorem isSelfAdjoint_propagatorGram : IsSelfAdjoint B.propagatorGram := by
  change star (B.fwdPropagator 1 * star (B.fwdPropagator 1)) =
    B.fwdPropagator 1 * star (B.fwdPropagator 1)
  rw [star_mul, star_star]

theorem propagatorGram_mul_inv : B.propagatorGram * B.propagatorGramInv = 1 := by
  have h1 : B.fwdPropagator 1 * (1 - B.fwd) = 1 := by
    simpa [one_smul] using B.fwdPropagator_mul_one_sub 1
  have h2 : star (B.fwdPropagator 1) * star (1 - B.fwd) = 1 := by
    have h := congrArg star (B.one_sub_mul_fwdPropagator 1)
    simpa [one_smul, star_mul] using h
  calc
    B.propagatorGram * B.propagatorGramInv
      = B.fwdPropagator 1 * (star (B.fwdPropagator 1) * star (1 - B.fwd)) * (1 - B.fwd) := by
          simp only [propagatorGram, propagatorGramInv, mul_assoc]
    _ = B.fwdPropagator 1 * (1 - B.fwd) := by
          rw [h2, mul_one]
    _ = 1 := h1

theorem propagatorGramInv_mul : B.propagatorGramInv * B.propagatorGram = 1 := by
  have h1 : (1 - B.fwd) * B.fwdPropagator 1 = 1 := by
    simpa [one_smul] using B.one_sub_mul_fwdPropagator 1
  have h2 : star (1 - B.fwd) * star (B.fwdPropagator 1) = 1 := by
    have h := congrArg star (B.fwdPropagator_mul_one_sub 1)
    simpa [one_smul, star_mul] using h
  calc
    B.propagatorGramInv * B.propagatorGram
      = star (1 - B.fwd) * ((1 - B.fwd) * B.fwdPropagator 1) * star (B.fwdPropagator 1) := by
          simp only [propagatorGram, propagatorGramInv, mul_assoc]
    _ = star (1 - B.fwd) * star (B.fwdPropagator 1) := by
          rw [h1, mul_one]
    _ = 1 := h2

theorem tracial_propagatorGram_ne_zero : B.tracial B.propagatorGram ≠ 0 := by
  intro h0
  have hcy : B.tracial (star (star (B.fwdPropagator 1)) * star (B.fwdPropagator 1)) = 0 := by
    simpa [propagatorGram, star_star] using h0
  have hK : star (B.fwdPropagator 1) = 0 := B.tracial_faithful (star (B.fwdPropagator 1)) hcy
  have hK' : B.fwdPropagator 1 = 0 := by
    simpa [star_star] using congrArg star hK
  have h1 : (1 : B.Alg) = 0 := by
    have h := B.fwdPropagator_mul_one_sub 1
    rw [hK', zero_mul] at h
    exact h.symm
  exact one_ne_zero h1

theorem tracial_propagatorGram_nonneg : (0 : ℂ) ≤ B.tracial B.propagatorGram := by
  have hpos := B.tracial.monotone' (star_mul_self_nonneg (star (B.fwdPropagator 1)))
  simpa [propagatorGram, star_star] using hpos

/-- Normalized propagator density `ρ_K = (τ (K * Kᴴ))⁻¹ • (K * Kᴴ)`. -/
noncomputable def propagatorDensity : B.Alg :=
  (B.tracial B.propagatorGram)⁻¹ • B.propagatorGram

/-- Inverse `ρ_K⁻¹ = (τ (K * Kᴴ)) • ((1 - B.fwd)ᴴ * (1 - B.fwd))`. -/
noncomputable def propagatorDensityInv : B.Alg :=
  (B.tracial B.propagatorGram) • B.propagatorGramInv

theorem propagatorDensity_mul_inv : B.propagatorDensity * B.propagatorDensityInv = 1 := by
  rw [propagatorDensity, propagatorDensityInv, smul_mul_smul_comm,
    inv_mul_cancel₀ B.tracial_propagatorGram_ne_zero, one_smul, B.propagatorGram_mul_inv]

theorem propagatorDensityInv_mul : B.propagatorDensityInv * B.propagatorDensity = 1 := by
  rw [propagatorDensity, propagatorDensityInv, smul_mul_smul_comm,
    mul_inv_cancel₀ B.tracial_propagatorGram_ne_zero, one_smul, B.propagatorGramInv_mul]

/-- Canonical propagator-dressed state `ω_K(x) = τ (ρ_K * x)` on `B.Alg`. -/
noncomputable def propagatorState : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x ↦ B.tracial (B.propagatorDensity * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun r x ↦ by rw [mul_smul_comm, map_smul]; rfl }
  monotone' := monotone_of_nonneg_star_mul_self
    { toFun := fun x ↦ B.tracial (B.propagatorDensity * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun r x ↦ by rw [mul_smul_comm, map_smul]; rfl }
    fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [propagatorDensity, smul_mul_assoc, map_smul, smul_eq_mul]
      refine inv_pos_complex_mul_nonneg B.tracial_propagatorGram_nonneg ?_
      have hcy : B.tracial (B.propagatorGram * (star x * x)) =
          B.tracial (star (x * B.fwdPropagator 1) * (x * B.fwdPropagator 1)) := by
        rw [propagatorGram, star_mul, mul_assoc (B.fwdPropagator 1),
          B.tracial_mul_comm (B.fwdPropagator 1)]
        simp only [mul_assoc]
      rw [hcy]
      have hpos := B.tracial.monotone' (star_mul_self_nonneg (x * B.fwdPropagator 1))
      simpa using hpos

@[simp]
theorem propagatorState_apply (x : B.Alg) :
    B.propagatorState x = B.tracial (B.propagatorDensity * x) :=
  rfl

@[simp]
theorem propagatorState_one : B.propagatorState 1 = 1 := by
  rw [propagatorState_apply, mul_one, propagatorDensity, map_smul, smul_eq_mul,
    inv_mul_cancel₀ B.tracial_propagatorGram_ne_zero]

theorem isFaithful_propagatorState : IsFaithful B.propagatorState := by
  intro x hx
  rw [propagatorState_apply, propagatorDensity, smul_mul_assoc, map_smul, smul_eq_mul] at hx
  have hne : (B.tracial B.propagatorGram)⁻¹ ≠ 0 :=
    inv_ne_zero B.tracial_propagatorGram_ne_zero
  have htr0 : B.tracial (B.propagatorGram * (star x * x)) = 0 :=
    (mul_eq_zero.mp hx).resolve_left hne
  have hcy : B.tracial (star (x * B.fwdPropagator 1) * (x * B.fwdPropagator 1)) = 0 := by
    rw [← htr0, propagatorGram, star_mul, mul_assoc (B.fwdPropagator 1),
      B.tracial_mul_comm (B.fwdPropagator 1)]
    simp only [mul_assoc]
  have hxK : x * B.fwdPropagator 1 = 0 := B.tracial_faithful (x * B.fwdPropagator 1) hcy
  have h1 : B.fwdPropagator 1 * (1 - B.fwd) = 1 := by
    simpa [one_smul] using B.fwdPropagator_mul_one_sub 1
  calc
    x = x * (B.fwdPropagator 1 * (1 - B.fwd)) := by rw [h1, mul_one]
    _ = (x * B.fwdPropagator 1) * (1 - B.fwd) := by rw [mul_assoc]
    _ = 0 := by rw [hxK, zero_mul]

/-- `B.propagatorState` is tracial if and only if `B.fwd = 0`. -/
theorem propagatorState_tracial_iff_fwd_eq_zero :
    (∀ x y : B.Alg, B.propagatorState (x * y) = B.propagatorState (y * x)) ↔ B.fwd = 0 := by
  constructor
  · intro htr
    have hcomm_density : ∀ y : B.Alg, B.propagatorDensity * y = y * B.propagatorDensity := by
      intro y
      apply sub_eq_zero.mp
      apply B.tracial_eq_zero_of_mul_eq_zero
      intro x
      have hxy := htr y x
      rw [propagatorState_apply, propagatorState_apply] at hxy
      have h1 : B.tracial ((B.propagatorDensity * y) * x) =
          B.tracial (B.propagatorDensity * (y * x)) := by
        rw [mul_assoc]
      have h2 : B.tracial ((y * B.propagatorDensity) * x) =
          B.tracial (B.propagatorDensity * (x * y)) := by
        rw [mul_assoc, B.tracial_mul_comm y, ← mul_assoc]
      rw [sub_mul, map_sub, h1, h2, hxy, sub_self]
    have hcomm_gram : ∀ y : B.Alg, B.propagatorGram * y = y * B.propagatorGram := by
      intro y
      have hd := hcomm_density y
      have hc := B.tracial_propagatorGram_ne_zero
      have hscaled := congrArg ((B.tracial B.propagatorGram) • ·) hd
      simp only [propagatorDensity, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_inv_cancel₀ hc, one_smul] at hscaled
      exact hscaled
    have hcomm_inv : ∀ y : B.Alg, B.propagatorGramInv * y = y * B.propagatorGramInv := by
      intro y
      calc
        B.propagatorGramInv * y
          = B.propagatorGramInv * y * (B.propagatorGram * B.propagatorGramInv) := by
              rw [B.propagatorGram_mul_inv, mul_one]
        _ = B.propagatorGramInv * (y * B.propagatorGram) * B.propagatorGramInv := by
              simp only [mul_assoc]
        _ = B.propagatorGramInv * (B.propagatorGram * y) * B.propagatorGramInv := by
              rw [hcomm_gram y]
        _ = (B.propagatorGramInv * B.propagatorGram) * y * B.propagatorGramInv := by
              simp only [mul_assoc]
        _ = y * B.propagatorGramInv := by
              rw [B.propagatorGramInv_mul, one_mul]
    have hinv_cent : ∃ c : ℂ, B.propagatorGramInv = c • (1 : B.Alg) :=
      B.trivial_center B.propagatorGramInv hcomm_inv
    rcases hinv_cent with ⟨c, hc⟩
    have hinv_expand : B.propagatorGramInv = 1 - B.symGen + B.bwd * B.fwd := by
      rw [propagatorGramInv, star_sub, star_one, star_fwd, sub_mul, mul_sub, mul_sub,
        one_mul, one_mul, mul_one, symGen]
      abel
    have hflip_inv : B.flipAut B.propagatorGramInv = 1 - B.symGen + B.fwd * B.bwd := by
      rw [hinv_expand, map_add, map_sub, map_one, B.flipAut_symGen, map_mul, B.flipAut_bwd,
        B.flipAut_fwd, star_fwd]
    have hflip_eq : B.flipAut B.propagatorGramInv = B.propagatorGramInv := by
      rw [hc, map_smul, map_one]
    have hnormal : B.fwd * B.bwd = B.bwd * B.fwd := by
      have h := hflip_inv.symm.trans (hflip_eq.trans hinv_expand)
      exact add_left_cancel h
    exact B.commute_bwd_fwd_iff_fwd_eq_zero.mp hnormal.symm
  · intro hf x y
    rw [(B.commute_all_iff_fwd_eq_zero.mpr hf x y).eq]

/-- `flipAut`-invariant symmetrization `(ω_K + ω_K ∘ flipAut) / 2` of `B.propagatorState`. -/
noncomputable def symPropagatorState : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap :=
    ((2 : ℂ)⁻¹) • (B.propagatorState.toLinearMap +
      (pullbackPosMap B.flipAut.toStarAlgHom B.propagatorState).toLinearMap)
  monotone' := monotone_of_nonneg_star_mul_self _ fun x ↦ by
    dsimp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    refine inv_pos_complex_mul_nonneg (by norm_num : (0 : ℂ) ≤ 2) (add_nonneg ?_ ?_)
    · have h := B.propagatorState.monotone' (star_mul_self_nonneg x)
      simpa using h
    · have h := (pullbackPosMap B.flipAut.toStarAlgHom
        B.propagatorState).monotone' (star_mul_self_nonneg x)
      simpa using h

@[simp]
theorem symPropagatorState_apply (x : B.Alg) :
    B.symPropagatorState x =
      (2 : ℂ)⁻¹ * (B.propagatorState x + B.propagatorState (B.flipAut x)) :=
  rfl

@[simp]
theorem symPropagatorState_one : B.symPropagatorState 1 = 1 := by
  rw [symPropagatorState_apply, map_one B.flipAut, B.propagatorState_one]
  norm_num

theorem symPropagatorState_flipAut (x : B.Alg) :
    B.symPropagatorState (B.flipAut x) = B.symPropagatorState x := by
  rw [symPropagatorState_apply, symPropagatorState_apply, B.flipAut_flipAut, add_comm]

theorem isFaithful_symPropagatorState : IsFaithful B.symPropagatorState := by
  intro x hx
  rw [symPropagatorState_apply] at hx
  have h2 : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  have hsum : B.propagatorState (star x * x) + B.propagatorState (B.flipAut (star x * x)) = 0 :=
    (mul_eq_zero.mp hx).resolve_left h2
  have hpos1 : (0 : ℂ) ≤ B.propagatorState (star x * x) := by
    simpa using B.propagatorState.monotone' (star_mul_self_nonneg x)
  have hpos2 : (0 : ℂ) ≤ B.propagatorState (B.flipAut (star x * x)) := by
    have h := (pullbackPosMap B.flipAut.toStarAlgHom B.propagatorState).monotone'
      (star_mul_self_nonneg x)
    simpa [pullbackPosMap_apply] using h
  have hre1 : 0 ≤ (B.propagatorState (star x * x)).re := (Complex.le_def.mp hpos1).1
  have him1 : (B.propagatorState (star x * x)).im = 0 := (Complex.le_def.mp hpos1).2.symm
  have hre2 : 0 ≤ (B.propagatorState (B.flipAut (star x * x))).re := (Complex.le_def.mp hpos2).1
  have hre_sum : (B.propagatorState (star x * x)).re +
      (B.propagatorState (B.flipAut (star x * x))).re = 0 := by
    have := congrArg Complex.re hsum
    simpa using this
  have hre0 : (B.propagatorState (star x * x)).re = 0 := by linarith
  have hzero : B.propagatorState (star x * x) = 0 := Complex.ext hre0 him1
  exact B.isFaithful_propagatorState x hzero

/-- All odd powers of `B.fwd` vanish in `B.tracial` by `signAut`-invariance. -/
theorem odd_pow_fwd_eq_zero (k : ℕ) : B.tracial (B.fwd ^ (2 * k + 1)) = 0 := by
  have hinv := B.tracial_signAut (B.fwd ^ (2 * k + 1))
  have hneg : B.signAut (B.fwd ^ (2 * k + 1)) = -(B.fwd ^ (2 * k + 1)) := by
    rw [map_pow, B.signAut_fwd, Odd.neg_pow ⟨k, rfl⟩]
  rw [hneg, map_neg] at hinv
  have h2 : (2 : ℂ) * B.tracial (B.fwd ^ (2 * k + 1)) = 0 := by
    rw [two_mul]
    calc
      B.tracial (B.fwd ^ (2 * k + 1)) + B.tracial (B.fwd ^ (2 * k + 1))
        = -B.tracial (B.fwd ^ (2 * k + 1)) + B.tracial (B.fwd ^ (2 * k + 1)) := by rw [hinv]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- All odd powers of `B.symGen` vanish in `B.tracial` by `signAut`-invariance. -/
theorem odd_pow_symGen_eq_zero (k : ℕ) : B.tracial (B.symGen ^ (2 * k + 1)) = 0 := by
  have hinv := B.tracial_signAut (B.symGen ^ (2 * k + 1))
  have hneg : B.signAut (B.symGen ^ (2 * k + 1)) = -(B.symGen ^ (2 * k + 1)) := by
    rw [map_pow, B.signAut_symGen, Odd.neg_pow ⟨k, rfl⟩]
  rw [hneg, map_neg] at hinv
  have h2 : (2 : ℂ) * B.tracial (B.symGen ^ (2 * k + 1)) = 0 := by
    rw [two_mul]
    calc
      B.tracial (B.symGen ^ (2 * k + 1)) + B.tracial (B.symGen ^ (2 * k + 1))
        = -B.tracial (B.symGen ^ (2 * k + 1)) + B.tracial (B.symGen ^ (2 * k + 1)) := by rw [hinv]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- All odd powers of `B.fluxGen` vanish in `B.tracial` by `flipAut`-invariance. -/
theorem odd_pow_fluxGen_eq_zero (k : ℕ) : B.tracial (B.fluxGen ^ (2 * k + 1)) = 0 := by
  have hinv := B.tracial_flipAut (B.fluxGen ^ (2 * k + 1))
  have hneg : B.flipAut (B.fluxGen ^ (2 * k + 1)) = -(B.fluxGen ^ (2 * k + 1)) := by
    rw [map_pow, B.flipAut_fluxGen, Odd.neg_pow ⟨k, rfl⟩]
  rw [hneg, map_neg] at hinv
  have h2 : (2 : ℂ) * B.tracial (B.fluxGen ^ (2 * k + 1)) = 0 := by
    rw [two_mul]
    calc
      B.tracial (B.fluxGen ^ (2 * k + 1)) + B.tracial (B.fluxGen ^ (2 * k + 1))
        = -B.tracial (B.fluxGen ^ (2 * k + 1)) + B.tracial (B.fluxGen ^ (2 * k + 1)) := by
          rw [hinv]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- GNS rank lower bound `B.causalDepth ≤ Module.rank ℂ B.tracial.GNS`. -/
theorem causal_depth_le_rank_gns : (B.causalDepth : Cardinal) ≤ Module.rank ℂ B.tracial.GNS := by
  let d := B.causalDepth
  have hne : ∀ k < d, B.fwd ^ k ≠ 0 := fun k hk ↦ B.fwd_pow_ne_zero_of_lt_causalDepth hk
  have hd_pos : 0 < d := B.one_le_causalDepth
  have htop_ne : B.fwd ^ (d - 1) ≠ 0 := hne (d - 1) (Nat.sub_lt hd_pos Nat.one_pos)
  have htop_op : B.tracial.gnsStarAlgHom (B.fwd ^ (d - 1)) ≠ 0 := fun h0 ↦
    htop_ne (gnsStarAlgHom_injective_of_isFaithful B.tracial_faithful (h0.trans (map_zero _).symm))
  have hv_exists : ∃ v : B.tracial.GNS, B.tracial.gnsStarAlgHom (B.fwd ^ (d - 1)) v ≠ 0 := by
    by_contra hall
    apply htop_op
    ext v
    by_contra hvn
    exact hall ⟨v, hvn⟩
  rcases hv_exists with ⟨v, hv⟩
  let T : B.tracial.GNS →L[ℂ] B.tracial.GNS := B.tracial.gnsStarAlgHom B.fwd
  have hT_pow : ∀ k : ℕ, (T ^ k) v = B.tracial.gnsStarAlgHom (B.fwd ^ k) v := fun k ↦ by
    rw [← map_pow]
  have hTd : T ^ d = 0 := by
    rw [← map_pow, B.fwd_pow_causalDepth, map_zero]
  have hli : LinearIndependent ℂ (fun i : Fin d ↦ (T ^ i.val) v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero : ∀ m : ℕ, ∀ i : Fin d, i.val < m → c i = 0 := by
      intro m
      induction m with
      | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
      | succ m ih =>
        intro i hi
        by_cases hlt : i.val < m
        · exact ih i hlt
        · have him : i.val = m := by omega
          have happly : (T ^ (d - 1 - m)) (∑ j : Fin d, c j • (T ^ j.val) v) = 0 := by
            rw [hc, map_zero]
          rw [map_sum] at happly
          have hterm : ∀ j : Fin d, j ≠ i →
              (T ^ (d - 1 - m)) (c j • (T ^ j.val) v) = 0 := by
            intro j hji
            rw [map_smul]
            by_cases hjm : j.val < m
            · rw [ih j hjm, zero_smul]
            · have hjgt : m < j.val := by
                have hne_val : j.val ≠ m := fun heq ↦ hji (Fin.ext (heq.trans him.symm))
                omega
              have hge : d ≤ (d - 1 - m) + j.val := by omega
              have hpow0 : T ^ ((d - 1 - m) + j.val) = 0 := by
                rw [← Nat.add_sub_of_le hge, pow_add, hTd, zero_mul]
              have hcomp : (T ^ (d - 1 - m)) ((T ^ j.val) v) = (T ^ ((d - 1 - m) + j.val)) v := by
                rw [pow_add]
                rfl
              rw [hcomp, hpow0, zero_apply, smul_zero]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ hterm j hji)
            (fun hi' ↦ absurd (Finset.mem_univ i) hi'), map_smul] at happly
          have hsum_idx : (d - 1 - m) + i.val = d - 1 := by omega
          have hcomp : (T ^ (d - 1 - m)) ((T ^ i.val) v) = (T ^ (d - 1)) v := by
            conv_rhs => rw [← hsum_idx, pow_add]
            rfl
          rw [hcomp, hT_pow] at happly
          exact (smul_eq_zero.mp happly).resolve_right hv
    intro i
    exact hzero d i i.isLt
  have hcard := hli.cardinal_lift_le_rank
  simpa [Cardinal.mk_fin] using hcard

/-- The canonical GNS space `B.tracial.GNS` has rank at least `2` if and only if `B.Alg` is
non-commutative. -/
theorem two_le_rank_gns_iff :
    (2 : Cardinal) ≤ Module.rank ℂ B.tracial.GNS ↔ ∃ x y : B.Alg, ¬ Commute x y := by
  constructor
  · intro hrank
    by_contra hall
    push Not at hall
    let L : Submodule ℂ B.tracial.GNS := Submodule.span ℂ ({gnsCyclicVector B.tracial} : Set _)
    have hL_fin : FiniteDimensional ℂ L :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
    have hL_closed : IsClosed (L : Set B.tracial.GNS) := Submodule.isClosed_of_finiteDimensional L
    have hrange_sub : Set.range (fun a : B.Alg ↦
        B.tracial.gnsStarAlgHom a (gnsCyclicVector B.tracial)) ⊆ (L : Set B.tracial.GNS) := by
      rintro _ ⟨a, rfl⟩
      rcases B.exists_smul_one_iff_commute.mpr hall a with ⟨c, rfl⟩
      dsimp only
      rw [map_smul, map_one, smul_apply, one_apply_eq_self]
      exact L.smul_mem c (Submodule.subset_span rfl)
    have hL_top : L = ⊤ := top_unique fun v _ ↦ by
      have hv : v ∈ closure (Set.range fun a : B.Alg ↦
          B.tracial.gnsStarAlgHom a (gnsCyclicVector B.tracial)) := by
        rw [(gns_cyclicVector_denseRange B.tracial).closure_eq]
        trivial
      exact closure_minimal hrange_sub hL_closed hv
    have hle : Module.rank ℂ B.tracial.GNS ≤ 1 := by
      calc
        Module.rank ℂ B.tracial.GNS = Module.rank ℂ L := by
          rw [hL_top]
          exact (Submodule.topEquiv.rank_eq).symm
        _ ≤ Cardinal.mk ({gnsCyclicVector B.tracial} : Set B.tracial.GNS) := rank_span_le _
        _ = 1 := Cardinal.mk_singleton _
    have h21 : (2 : Cardinal) ≤ 1 := le_trans hrank hle
    norm_num at h21
  · intro hnc
    have hf : B.fwd ≠ 0 := B.exists_not_commute_iff_fwd_ne_zero.mp hnc
    have hd : 2 ≤ B.causalDepth := by
      by_contra hlt
      have hle : B.causalDepth ≤ 1 := by omega
      have h1 : B.fwd ^ 1 = 0 := by
        rw [← Nat.add_sub_of_le hle, pow_add, B.fwd_pow_causalDepth, zero_mul]
      rw [pow_one] at h1
      exact hf h1
    have hcast : (2 : Cardinal) ≤ (B.causalDepth : Cardinal) := by exact_mod_cast hd
    exact le_trans hcast B.causal_depth_le_rank_gns

end BoundedSystem
