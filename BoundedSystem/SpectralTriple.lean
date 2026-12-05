module

public import BoundedSystem.RGFlow
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
This module constructs a Christensen–Ivan AF spectral triple on the GNS Hilbert space of any
`BoundedSystem` via lossy depth truncation and weighted Haar wavelets:

- GNS commutator `gnsComm ω T a = T.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp T` and
  Christensen–Ivan spectral dimension `spectralDim s₁ s₂ ω = log ‖s₁ + s₂‖² / log(w₂/w₁)` with
  `*-automorphism` invariance (`spectralDim_aut`) and positivity (`spectralDim_pos`).
- Christensen–Ivan lossy-truncation witnesses (`exists_christensen_ivan_spectral_triple_witness` and
  `exists_christensen_ivan_spectral_dimension_witness`), with orthogonal Haar-wavelet slices
  `Q₀, Q₁, Q₂`, norm-convergent self-adjoint compact resolvent `R_D = ∑' N, (w₁ / w₂)^N • Q_N`
  with geometric slice decay and non-surjectivity (unbounded `D = R_D⁻¹`), UV commutation
  (`gnsComm ω Q₂ P₁ = 0`), nontrivial spectral commutator (`gnsComm ω R_D P₁ ≠ 0`), and critical
  `p`-summability balance `log ‖s₁ + s₂‖² + spectralDim s₁ s₂ ω * log ‖R_D.comp Q₁‖ = 0`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

section GNSOperators

/-- Commutator `[T, π_ω(a)]` of a bounded operator `T : ω.GNS →L[ℂ] ω.GNS` with the GNS
representation of `a : B.Alg`. -/
noncomputable def gnsComm (ω : B.Alg →ₚ[ℂ] ℂ) (T : ω.GNS →L[ℂ] ω.GNS) (a : B.Alg) :
    ω.GNS →L[ℂ] ω.GNS :=
  T.comp (ω.gnsStarAlgHom a) - (ω.gnsStarAlgHom a).comp T

theorem gnsStarAlgHom_mul_apply {ω : B.Alg →ₚ[ℂ] ℂ} (a b : B.Alg) (v : ω.GNS) :
    ω.gnsStarAlgHom a (ω.gnsStarAlgHom b v) = ω.gnsStarAlgHom (a * b) v := by
  rw [map_mul]; rfl

theorem gns_inner_selfAdjoint_eq {ω : B.Alg →ₚ[ℂ] ℂ} {a b : B.Alg} (ha : IsSelfAdjoint a) :
    ⟪ω.gnsStarAlgHom a (gnsCyclicVector ω), ω.gnsStarAlgHom b (gnsCyclicVector ω)⟫_ℂ =
      ω (a * b) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, ha.star_eq, B.gnsStarAlgHom_mul_apply]
  exact gns_expectation ω (a * b)

/-- Christensen–Ivan spectral dimension `log ‖s₁ + s₂‖² / log (w₂ / w₁)` of a Cuntz pair `(s₁, s₂)`
in state `ω`, where `wᵢ = (ω (sᵢ * star sᵢ)).re`. On the diagonal Haar-wavelet filtration
(`rank Q_{n+1} = 2^n`, slice norm `(w₁ / w₂)^n`), this is the abscissa of convergence for
`p`-summability of `R_D`. -/
noncomputable def spectralDim (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) : ℝ :=
  Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) /
    Real.log ((ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re)

/-- `spectralDim` is invariant under every `*-algebra` automorphism `Φ`. -/
theorem spectralDim_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (s₁ s₂ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) :
    B.spectralDim s₁ s₂ (pullbackPosMap Φ.toStarAlgHom ω) = B.spectralDim (Φ s₁) (Φ s₂) ω := by
  simp only [spectralDim, pullbackPosMap_apply, StarAlgEquiv.toStarAlgHom_apply, map_mul,
    map_star, ← map_add, StarAlgEquiv.norm_map]

/-- Any asymmetric Cuntz pair (`0 < w₁ < w₂`) has positive spectral dimension. -/
theorem spectralDim_pos {s₁ s₂ : B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hw1 : 0 < (ω (s₁ * star s₁)).re)
    (hw12 : (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re) :
    0 < B.spectralDim s₁ s₂ ω := by
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : IsProjection (s₁ * star s₁) :=
      ⟨by rw [mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul],
       by change star (s₁ * star s₁) = _; rw [star_mul, star_star]⟩
    have hmul : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
      have h : (s₁ * star s₁) * (s₁ * star s₁ + s₂ * star s₂) = s₁ * star s₁ := by
        rw [hsum, mul_one]
      rw [mul_add, hP1.1] at h
      exact add_left_cancel (by rw [add_zero]; exact h)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * ((s₁ * star s₁) * (s₂ * star s₂)) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hmul, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12
    simpa [star_mul, star_star] using h
  have hnorm2 : ‖s₁ + s₂‖ * ‖s₁ + s₂‖ = 2 := by
    have hstar : star (s₁ + s₂) * (s₁ + s₂) = (2 : ℂ) • (1 : B.Alg) := by
      rw [star_add, add_mul, mul_add, mul_add, h1, h12, h21, h2, add_zero, zero_add, two_smul]
    rw [← CStarRing.norm_star_mul_self, hstar, norm_smul, norm_one, mul_one]
    norm_num
  have hnum : 0 < Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) := by
    rw [hnorm2]; exact Real.log_pos one_lt_two
  have hden : 0 < Real.log ((ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re) :=
    Real.log_pos ((one_lt_div hw1).mpr hw12)
  exact div_pos hnum hden

end GNSOperators

section ChristensenIvan

set_option maxHeartbeats 600000 in
-- Haar-wavelet spectral triple keeps List Bool / ℕ / Hilbert-space helpers local for AuditProject
/-- Every `BoundedSystem` admits an asymmetric RG-fixed state `ω`, orthogonal lossy-truncation slice
projections `Q₀, Q₁, Q₂ : ω.GNS →L[ℂ] ω.GNS`, a self-adjoint compact resolvent
`R_D : ω.GNS →L[ℂ] ω.GNS` whose slice eigenvalues decay
(`0 < ‖R_D.comp Q₂‖ < ‖R_D.comp Q₁‖ < ‖R_D.comp Q₀‖ = 1`) and accumulate at `0`
(`¬ Function.Surjective R_D`, witnessing unboundedness of `D = R_D⁻¹`), and a depth-1 diagonal
element `P₁` commuting with finer UV slices (`gnsComm ω Q₂ P₁ = 0`,
`gnsComm ω (R_D.comp Q₂) P₁ = 0`) while having nontrivial spectral commutator
`gnsComm ω R_D P₁ ≠ 0`. -/
theorem exists_christensen_ivan_spectral_triple_witness :
    ∃ (s₁ s₂ P₁ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
      (Q₀ Q₁ Q₂ R_D : ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      Q₀.comp Q₀ = Q₀ ∧ IsSelfAdjoint Q₀ ∧
      Q₁.comp Q₁ = Q₁ ∧ IsSelfAdjoint Q₁ ∧
      Q₂.comp Q₂ = Q₂ ∧ IsSelfAdjoint Q₂ ∧
      Q₀.comp Q₁ = 0 ∧ Q₀.comp Q₂ = 0 ∧ Q₁.comp Q₂ = 0 ∧
      IsSelfAdjoint R_D ∧
      ¬ Function.Surjective R_D ∧
      0 < ‖R_D.comp Q₂‖ ∧
      ‖R_D.comp Q₂‖ < ‖R_D.comp Q₁‖ ∧
      ‖R_D.comp Q₁‖ < ‖R_D.comp Q₀‖ ∧
      ‖R_D.comp Q₀‖ = 1 ∧
      ‖R_D.comp Q₁‖ = (ω (s₁ * star s₁)).re / (ω (s₂ * star s₂)).re ∧
      ‖R_D.comp Q₂‖ = ‖R_D.comp Q₁‖ * ‖R_D.comp Q₁‖ ∧
      B.gnsComm ω Q₂ P₁ = 0 ∧
      B.gnsComm ω (R_D.comp Q₂) P₁ = 0 ∧
      B.gnsComm ω R_D P₁ ≠ 0 := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, _, ω, _, h1, h2, hsum, _, _, _, hω1, _, hw1_pos, hw1_lt_w2, hw2_lt1, hωfix, _⟩
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : P₁ * P₁ = P₁ := by
      dsimp only [P₁]
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : P₁ * P₂ = 0 := by
      have h := congrArg (fun u ↦ P₁ * u) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * (P₁ * P₂) * s₂ := by dsimp only [P₁, P₂]; simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  have hP₁_proj : IsProjection P₁ :=
    ⟨by dsimp only [P₁]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  rcases B.weighted_pair_kms h1 h2 hsum hωfix with ⟨hωc11, hωc22, _, _, _, _, _, _⟩
  let w₁ : ℂ := ω P₁
  let w₂ : ℂ := ω P₂
  have hw2_pos : 0 < w₂.re := lt_trans hw1_pos hw1_lt_w2
  have hnn_p : ∀ t : B.Alg, (0 : ℂ) ≤ ω (t * star t) := fun t ↦ by
    have h0 : (0 : B.Alg) ≤ star (star t) * (star t) := star_mul_self_nonneg (star t)
    rw [star_star] at h0
    have hle : ω 0 ≤ ω (t * star t) := ω.monotone h0
    rwa [map_zero] at hle
  have hw₁_eq : w₁ = (w₁.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₁)).2.symm, w₁, P₁])
  have hw₂_eq : w₂ = (w₂.re : ℂ) :=
    Complex.ext rfl (by simp [(Complex.le_def.mp (hnn_p s₂)).2.symm, w₂, P₂])
  have hw_sum_re : w₁.re + w₂.re = 1 := by
    have hs : w₁ + w₂ = 1 := by dsimp only [w₁, w₂, P₁, P₂]; rw [← map_add, hsum, hω1]
    have h := congrArg Complex.re hs; simpa only [Complex.add_re, Complex.one_re] using h
  let sgen : Bool → B.Alg := fun b ↦ if b then s₂ else s₁
  let word : List Bool → B.Alg := List.foldr (fun b acc ↦ sgen b * acc) 1
  let diagProj : List Bool → B.Alg := fun l ↦ word l * star (word l)
  let wt : List Bool → ℝ := List.foldr (fun b acc ↦ (if b then w₂.re else w₁.re) * acc) 1
  have hsgen_iso : ∀ b : Bool, star (sgen b) * sgen b = 1 := fun b ↦ by cases b <;> assumption
  have hsgen_orth : ∀ a b : Bool, a ≠ b → star (sgen a) * sgen b = 0 := fun a b hab ↦ by
    cases a <;> cases b <;> first | exact absurd rfl hab | assumption
  have hword_iso : ∀ l : List Bool, star (word l) * word l = 1 := fun l ↦ by
    induction l with
    | nil => simp [word]
    | cons b tl ih =>
      change star (sgen b * word tl) * (sgen b * word tl) = 1
      calc star (sgen b * word tl) * (sgen b * word tl)
          = star (word tl) * (star (sgen b) * sgen b) * word tl := by
            rw [star_mul]; simp only [mul_assoc]
        _ = 1 := by rw [hsgen_iso b, mul_one, ih]
  have hword_append : ∀ l₁ l₂ : List Bool, word (l₁ ++ l₂) = word l₁ * word l₂ := fun l₁ l₂ ↦ by
    induction l₁ with
    | nil => simp [word]
    | cons b tl ih => simp [word, ih, mul_assoc]
  have hdiag_sa : ∀ l : List Bool, IsSelfAdjoint (diagProj l) := fun l ↦ by
    change star (word l * star (word l)) = word l * star (word l); rw [star_mul, star_star]
  have hdiag_mul_self : ∀ l : List Bool, diagProj l * diagProj l = diagProj l := fun l ↦ by
    dsimp only [diagProj]
    calc word l * star (word l) * (word l * star (word l))
        = word l * (star (word l) * word l) * star (word l) := by simp only [mul_assoc]
      _ = word l * star (word l) := by rw [hword_iso l, mul_one]
  have hdiag_prefix_zero : ∀ {l m : List Bool}, l.length ≤ m.length → ¬ l <+: m →
      diagProj l * diagProj m = 0 := by
    intro l
    induction l with
    | nil => intro m _ hnp; exact absurd List.nil_prefix hnp
    | cons a tl ih =>
      intro m hlen hnp
      cases m with
      | nil => simp at hlen
      | cons b tm =>
        dsimp only [diagProj]
        change (sgen a * word tl) * star (sgen a * word tl) *
            ((sgen b * word tm) * star (sgen b * word tm)) = 0
        rw [star_mul, star_mul]
        by_cases hab : a = b
        · subst hab
          have hnp' : ¬ tl <+: tm := fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
          have hih := ih (by simpa using hlen) hnp'
          dsimp only [diagProj] at hih
          calc sgen a * word tl * (star (word tl) * star (sgen a)) *
                (sgen a * word tm * (star (word tm) * star (sgen a)))
              = sgen a * word tl * star (word tl) * (star (sgen a) * sgen a) *
                  word tm * star (word tm) * star (sgen a) := by simp only [mul_assoc]
            _ = sgen a * (word tl * star (word tl) * (word tm * star (word tm))) *
                  star (sgen a) := by rw [hsgen_iso a, mul_one]; simp only [mul_assoc]
            _ = 0 := by rw [hih, mul_zero, zero_mul]
        · calc sgen a * word tl * (star (word tl) * star (sgen a)) *
                (sgen b * word tm * (star (word tm) * star (sgen b)))
              = sgen a * word tl * star (word tl) * (star (sgen a) * sgen b) *
                  word tm * star (word tm) * star (sgen b) := by simp only [mul_assoc]
            _ = 0 := by rw [hsgen_orth a b hab, mul_zero, zero_mul, zero_mul, zero_mul]
  have hdiag_orth_len : ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length → l₁ ≠ l₂ →
      diagProj l₁ * diagProj l₂ = 0 := fun hlen hne ↦
    hdiag_prefix_zero hlen.le fun hp ↦ hne (List.IsPrefix.eq_of_length hp hlen)
  have hdiag_prefix_mul : ∀ {l m : List Bool}, l <+: m → diagProj l * diagProj m = diagProj m := by
    intro l m hp
    rcases hp with ⟨r, rfl⟩
    dsimp only [diagProj]
    rw [hword_append, star_mul]
    calc word l * star (word l) * (word l * word r * (star (word r) * star (word l)))
        = word l * (star (word l) * word l) * word r * star (word r) * star (word l) := by
          simp only [mul_assoc]
      _ = word l * word r * (star (word r) * star (word l)) := by
          rw [hword_iso l, mul_one]; simp only [mul_assoc]
  have hwt_pos : ∀ l : List Bool, 0 < wt l := fun l ↦ by
    induction l with
    | nil => simp [wt]
    | cons b tl ih =>
      change 0 < (if b then w₂.re else w₁.re) * wt tl
      cases b
      · exact mul_pos hw1_pos ih
      · exact mul_pos hw2_pos ih
  have hwt_append : ∀ l₁ l₂ : List Bool, wt (l₁ ++ l₂) = wt l₁ * wt l₂ := fun l₁ l₂ ↦ by
    induction l₁ with
    | nil => simp [wt]
    | cons b tl ih =>
      change (if b then w₂.re else w₁.re) * wt (tl ++ l₂) =
        ((if b then w₂.re else w₁.re) * wt tl) * wt l₂
      rw [ih, mul_assoc]
  have hω_diag : ∀ l : List Bool, ω (diagProj l) = (wt l : ℂ) := fun l ↦ by
    induction l with
    | nil => simp [diagProj, word, wt, hω1]
    | cons b tl ih =>
      dsimp only [diagProj]
      change ω ((sgen b * word tl) * star (sgen b * word tl)) =
        (((if b then w₂.re else w₁.re) * wt tl : ℝ) : ℂ)
      rw [star_mul]
      have hassoc : (sgen b * word tl) * (star (word tl) * star (sgen b)) =
          sgen b * diagProj tl * star (sgen b) := by dsimp only [diagProj]; simp only [mul_assoc]
      rw [hassoc]
      cases b <;> simp only [sgen, ↓reduceIte, Bool.false_eq_true]
      · rw [hωc11, ih]; change w₁ * (wt tl : ℂ) = _; rw [hw₁_eq]; push_cast; rfl
      · rw [hωc22, ih]; change w₂ * (wt tl : ℂ) = _; rw [hw₂_eq]; push_cast; rfl
  let Ω : ω.GNS := gnsCyclicVector ω
  have hgnsComm_apply : ∀ (T : ω.GNS →L[ℂ] ω.GNS) (a : B.Alg) (ξ : ω.GNS),
      B.gnsComm ω T a ξ = T (ω.gnsStarAlgHom a ξ) - ω.gnsStarAlgHom a (T ξ) := fun _ _ _ ↦ rfl
  let rankOne : ω.GNS → (ω.GNS →L[ℂ] ω.GNS) := fun v ↦ (innerSL ℂ v).smulRight v
  have hrankOne_apply : ∀ v ξ : ω.GNS, rankOne v ξ = ⟪v, ξ⟫_ℂ • v := fun _ _ ↦ rfl
  have hrankOne_sa : ∀ v : ω.GNS, IsSelfAdjoint (rankOne v) := fun v ↦ by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext ξ
    refine ext_inner_left ℂ fun η ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hrankOne_apply, hrankOne_apply,
      inner_smul_left, inner_smul_right, ← inner_conj_symm v η, mul_comm, Complex.conj_conj]
  have hrankOne_comp_self : ∀ {v : ω.GNS}, ⟪v, v⟫_ℂ = 1 →
      (rankOne v).comp (rankOne v) = rankOne v := fun {v} hv ↦ by
    ext ξ
    rw [ContinuousLinearMap.comp_apply, hrankOne_apply, hrankOne_apply, inner_smul_right, hv,
      mul_one]
  have hproj_norm_eq_one : ∀ {P : ω.GNS →L[ℂ] ω.GNS},
      P.comp P = P → IsSelfAdjoint P → P ≠ 0 → ‖P‖ = 1 := fun {P} hP_idem hP_sa hP_ne ↦ by
    have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
      have h1' : star P * P = P := by rw [hP_sa.star_eq]; exact hP_idem
      rw [← CStarRing.norm_star_mul_self, h1']
    have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
    nlinarith
  have hsa_inner_right : ∀ {T : ω.GNS →L[ℂ] ω.GNS}, IsSelfAdjoint T →
      ∀ u v : ω.GNS, ⟪u, T v⟫_ℂ = ⟪T u, v⟫_ℂ := fun hT u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hT.star_eq]
  have hnot_surj_approx : ∀ {T : ω.GNS →L[ℂ] ω.GNS}, IsSelfAdjoint T →
      (∀ δ : ℝ, 0 < δ → ∃ (v : ω.GNS) (c : ℝ),
        ‖v‖ = 1 ∧ 0 ≤ c ∧ c < δ ∧ T v = (c : ℂ) • v) →
      ¬ Function.Surjective T := fun {T} hT happrox hsurj ↦ by
    have hopen : IsOpen (T '' Metric.ball (0 : ω.GNS) 1) :=
      (T.isOpenMap hsurj) _ Metric.isOpen_ball
    have h0mem : (0 : ω.GNS) ∈ T '' Metric.ball (0 : ω.GNS) 1 :=
      ⟨0, Metric.mem_ball_self zero_lt_one, map_zero T⟩
    rcases Metric.isOpen_iff.mp hopen 0 h0mem with ⟨δ, hδ_pos, hball⟩
    rcases happrox (δ / 2) (by positivity) with ⟨v, c, hv_norm, hc_nn, hc_lt, hTv⟩
    have hv_ball : ((δ / 2 : ℝ) : ℂ) • v ∈ Metric.ball (0 : ω.GNS) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
      linarith
    rcases hball hv_ball with ⟨u, hu_ball, hu_eq⟩
    have hu_lt1 : ‖u‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hu_ball
    have hv_self : ⟪v, v⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
    have hδ_le : δ / 2 ≤ c := by
      have h1' : δ / 2 = ‖⟪v, ((δ / 2 : ℝ) : ℂ) • v⟫_ℂ‖ := by
        rw [inner_smul_right, hv_self, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [h1', ← hu_eq, hsa_inner_right hT, hTv, inner_smul_left]
      simp only [Complex.conj_ofReal, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_nn]
      calc c * ‖⟪v, u⟫_ℂ‖
          ≤ c * (‖v‖ * ‖u‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm v u) hc_nn
        _ ≤ c * (1 * 1) := by
            rw [hv_norm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hu_lt1.le zero_le_one) hc_nn
        _ = c := by ring
    linarith
  have hcomm_ne_eig : ∀ {T : ω.GNS →L[ℂ] ω.GNS} {a : B.Alg} {u v : ω.GNS},
      IsSelfAdjoint T → T u = u → T v = ⟪v, T v⟫_ℂ • v → ⟪v, T v⟫_ℂ ≠ 1 →
      ⟪v, ω.gnsStarAlgHom a u⟫_ℂ ≠ 0 → B.gnsComm ω T a ≠ 0 :=
    fun {T a u v} hT hu hv hlam hcross h0 ↦ by
      have hvec := congrArg (fun S : ω.GNS →L[ℂ] ω.GNS ↦ ⟪v, S u⟫_ℂ) h0
      rw [hgnsComm_apply, zero_apply, inner_zero_right, inner_sub_right, sub_eq_zero,
        hsa_inner_right hT, hv, hu, inner_smul_left] at hvec
      have hreal : starRingEnd ℂ ⟪v, T v⟫_ℂ = ⟪v, T v⟫_ℂ := by
        rw [inner_conj_symm, ← hsa_inner_right hT]
      rw [hreal] at hvec
      exact hlam (mul_right_cancel₀ hcross (by rw [one_mul]; exact hvec))
  let eVec : List Bool → ω.GNS := fun l ↦
    (((Real.sqrt (wt l))⁻¹ : ℝ) : ℂ) • ω.gnsStarAlgHom (diagProj l) Ω
  have heVec_norm_sq : ∀ l : List Bool, ⟪eVec l, eVec l⟫_ℂ = 1 := fun l ↦ by
    dsimp only [eVec]
    rw [inner_smul_left, inner_smul_right, B.gns_inner_selfAdjoint_eq (hdiag_sa l),
      hdiag_mul_self, hω_diag]
    simp only [Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hsq : (Real.sqrt (wt l))⁻¹ * ((Real.sqrt (wt l))⁻¹ * wt l) = 1 := by
      have hpos : 0 < Real.sqrt (wt l) := Real.sqrt_pos.mpr (hwt_pos l)
      have hmul : Real.sqrt (wt l) * Real.sqrt (wt l) = wt l := Real.mul_self_sqrt (hwt_pos l).le
      field_simp [hpos.ne']; linarith
    rw [hsq, Complex.ofReal_one]
  have heVec_orth : ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length → l₁ ≠ l₂ →
      ⟪eVec l₁, eVec l₂⟫_ℂ = 0 := fun hlen hne ↦ by
    dsimp only [eVec]
    rw [inner_smul_left, inner_smul_right, B.gns_inner_selfAdjoint_eq (hdiag_sa _),
      hdiag_orth_len hlen hne, map_zero, mul_zero, mul_zero]
  have hinner_lin : ∀ (a b : ℝ) (u v z : ω.GNS),
      ⟪(a : ℂ) • u - (b : ℂ) • v, z⟫_ℂ = (a : ℂ) * ⟪u, z⟫_ℂ - (b : ℂ) * ⟪v, z⟫_ℂ := by
    intro a b u v z
    rw [inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  have hinner_rin : ∀ (a b : ℝ) (z u v : ω.GNS),
      ⟪z, (a : ℂ) • u - (b : ℂ) • v⟫_ℂ = (a : ℂ) * ⟪z, u⟫_ℂ - (b : ℂ) * ⟪z, v⟫_ℂ := by
    intro a b z u v
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
  let ψVec : List Bool → ω.GNS := fun l ↦
    ((Real.sqrt w₂.re : ℝ) : ℂ) • eVec (l ++ [false]) -
      ((Real.sqrt w₁.re : ℝ) : ℂ) • eVec (l ++ [true])
  have hψVec_self : ∀ l : List Bool, ⟪ψVec l, ψVec l⟫_ℂ = 1 := fun l ↦ by
    dsimp only [ψVec]
    have hne : l ++ [false] ≠ l ++ [true] := by simp
    have hlen : (l ++ [false]).length = (l ++ [true]).length := by simp
    rw [hinner_lin, hinner_rin, hinner_rin,
      heVec_norm_sq, heVec_norm_sq, heVec_orth hlen hne, heVec_orth hlen.symm hne.symm]
    simp only [mul_zero, mul_one, sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Real.mul_self_sqrt hw2_pos.le, Real.mul_self_sqrt hw1_pos.le, add_comm, hw_sum_re,
      Complex.ofReal_one]
  have heVec_prefix_inner : ∀ {l k : List Bool}, l <+: k →
      ⟪eVec l, eVec k⟫_ℂ = ((Real.sqrt (wt k) / Real.sqrt (wt l) : ℝ) : ℂ) := fun {l k} hp ↦ by
    dsimp only [eVec]
    rw [inner_smul_left, inner_smul_right, B.gns_inner_selfAdjoint_eq (hdiag_sa l),
      hdiag_prefix_mul hp, hω_diag, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    have hk : 0 < Real.sqrt (wt k) := Real.sqrt_pos.mpr (hwt_pos k)
    have hl : 0 < Real.sqrt (wt l) := Real.sqrt_pos.mpr (hwt_pos l)
    have hsq : Real.sqrt (wt k) * Real.sqrt (wt k) = wt k := Real.mul_self_sqrt (hwt_pos k).le
    field_simp [hk.ne', hl.ne']
    nlinarith
  have heVec_orth_ψVec : ∀ {l m : List Bool}, l.length ≤ m.length →
      ⟪eVec l, ψVec m⟫_ℂ = 0 := fun {l m} hlen ↦ by
    dsimp only [ψVec]
    rw [hinner_rin]
    by_cases hp : l <+: m
    · have hp1 : l <+: m ++ [false] := hp.trans (List.prefix_append m [false])
      have hp2 : l <+: m ++ [true] := hp.trans (List.prefix_append m [true])
      rw [heVec_prefix_inner hp1, heVec_prefix_inner hp2, hwt_append, hwt_append]
      have hwf : wt [false] = w₁.re := by simp [wt]
      have hwt' : wt [true] = w₂.re := by simp [wt]
      rw [hwf, hwt', Real.sqrt_mul (hwt_pos m).le, Real.sqrt_mul (hwt_pos m).le,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      have h0 : Real.sqrt w₂.re * (Real.sqrt (wt m) * Real.sqrt w₁.re / Real.sqrt (wt l)) -
          Real.sqrt w₁.re * (Real.sqrt (wt m) * Real.sqrt w₂.re / Real.sqrt (wt l)) = 0 := by ring
      rw [h0, Complex.ofReal_zero]
    · have hnp_ext : ∀ b : Bool, ¬ l <+: m ++ [b] := fun b h ↦ by
        rcases h with ⟨r, hr⟩
        have hl : l = m.take l.length := by
          have := congrArg (List.take l.length) hr
          rw [List.take_left, List.take_append_of_le_length hlen] at this
          exact this
        exact hp ⟨m.drop l.length, by
          have h := List.take_append_drop l.length m
          rwa [← hl] at h⟩
      have hzero : ∀ b : Bool, ⟪eVec l, eVec (m ++ [b])⟫_ℂ = 0 := fun b ↦ by
        dsimp only [eVec]
        rw [inner_smul_left, inner_smul_right, B.gns_inner_selfAdjoint_eq (hdiag_sa l),
          hdiag_prefix_zero (by simp; omega) (hnp_ext b), map_zero, mul_zero, mul_zero]
      rw [hzero false, hzero true, mul_zero, mul_zero, sub_zero]
  have hψVec_orth : ∀ {l m : List Bool}, l ≠ m → ⟪ψVec l, ψVec m⟫_ℂ = 0 := fun {l m} hne ↦ by
    rcases lt_trichotomy l.length m.length with hlt | heq | hgt
    · dsimp only [ψVec]
      rw [hinner_lin, heVec_orth_ψVec (by simp; omega), heVec_orth_ψVec (by simp; omega)]
      simp
    · dsimp only [ψVec]
      have hlen1 : (l ++ [false]).length = (m ++ [false]).length := by simp [heq]
      have hlen2 : (l ++ [false]).length = (m ++ [true]).length := by simp [heq]
      have hlen3 : (l ++ [true]).length = (m ++ [false]).length := by simp [heq]
      have hlen4 : (l ++ [true]).length = (m ++ [true]).length := by simp [heq]
      have h1' : l ++ [false] ≠ m ++ [false] := fun h ↦ hne (List.append_inj_left' h rfl)
      have h2' : l ++ [false] ≠ m ++ [true] := by simp
      have h3' : l ++ [true] ≠ m ++ [false] := by simp
      have h4' : l ++ [true] ≠ m ++ [true] := fun h ↦ hne (List.append_inj_left' h rfl)
      rw [hinner_lin, hinner_rin, hinner_rin,
        heVec_orth hlen1 h1', heVec_orth hlen2 h2', heVec_orth hlen3 h3', heVec_orth hlen4 h4']
      simp
    · rw [← inner_conj_symm]
      have h0 : ⟪ψVec m, ψVec l⟫_ℂ = 0 := by
        dsimp only [ψVec]
        rw [hinner_lin, heVec_orth_ψVec (by simp; omega), heVec_orth_ψVec (by simp; omega)]
        simp
      rw [h0, map_zero]
  let Q : ℕ → (ω.GNS →L[ℂ] ω.GNS)
    | 0 => rankOne (eVec [])
    | n + 1 => ∑ f : Fin n → Bool, rankOne (ψVec (List.ofFn f))
  have hQ_sa : ∀ n : ℕ, IsSelfAdjoint (Q n) := fun n ↦ by
    cases n with
    | zero => exact hrankOne_sa (eVec [])
    | succ n =>
      change star (∑ f : Fin n → Bool, rankOne (ψVec (List.ofFn f))) = _
      rw [star_sum]
      exact Finset.sum_congr rfl fun f _ ↦ (hrankOne_sa _).star_eq
  have hQ_idem : ∀ n : ℕ, (Q n).comp (Q n) = Q n := fun n ↦ by
    cases n with
    | zero => exact hrankOne_comp_self (heVec_norm_sq [])
    | succ n =>
      dsimp only [Q]
      ext ξ
      simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.sum_eq_single f]
      · rw [hrankOne_apply, hrankOne_apply, inner_smul_right, hψVec_self, mul_one]
      · intro g _ hgf
        have hne : List.ofFn g ≠ List.ofFn f := fun h ↦ hgf (List.ofFn_injective h)
        rw [hrankOne_apply, hrankOne_apply, inner_smul_right, hψVec_orth hne, mul_zero,
          zero_smul]
      · intro hf; exact absurd (Finset.mem_univ f) hf
  have hQ_orth : ∀ {m n : ℕ}, m ≠ n → (Q m).comp (Q n) = 0 := fun {m n} hmn ↦ by
    cases m with
    | zero =>
      cases n with
      | zero => exact absurd rfl hmn
      | succ n =>
        dsimp only [Q]
        ext ξ
        simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum, zero_apply]
        refine Finset.sum_eq_zero fun f _ ↦ ?_
        rw [hrankOne_apply, hrankOne_apply, inner_smul_right, heVec_orth_ψVec (by simp),
          mul_zero, zero_smul]
    | succ m =>
      cases n with
      | zero =>
        dsimp only [Q]
        ext ξ
        simp only [ContinuousLinearMap.comp_apply, sum_apply, zero_apply]
        refine Finset.sum_eq_zero fun f _ ↦ ?_
        have h0 : ⟪ψVec (List.ofFn f), eVec []⟫_ℂ = 0 := by
          rw [← inner_conj_symm, heVec_orth_ψVec (by simp), map_zero]
        rw [hrankOne_apply, hrankOne_apply, inner_smul_right, h0, mul_zero, zero_smul]
      | succ n =>
        dsimp only [Q]
        ext ξ
        simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum, zero_apply]
        refine Finset.sum_eq_zero fun f _ ↦ Finset.sum_eq_zero fun g _ ↦ ?_
        have hne : List.ofFn g ≠ List.ofFn f := fun h ↦ by
          have hlen := congrArg List.length h
          simp only [List.length_ofFn] at hlen
          exact hmn (by omega)
        rw [hrankOne_apply, hrankOne_apply, inner_smul_right, hψVec_orth hne, mul_zero,
          zero_smul]
  have hQ_ne0 : ∀ n : ℕ, Q n ≠ 0 := fun n h0 ↦ by
    cases n with
    | zero =>
      have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ ⟪eVec [], T (eVec [])⟫_ℂ) h0
      simp only [Q, hrankOne_apply, heVec_norm_sq, one_smul, zero_apply,
        inner_zero_right] at h
      exact one_ne_zero h
    | succ n =>
      let f₀ : Fin n → Bool := fun _ ↦ false
      have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦
        ⟪ψVec (List.ofFn f₀), T (ψVec (List.ofFn f₀))⟫_ℂ) h0
      simp only [Q, sum_apply, zero_apply,
        inner_zero_right, inner_sum] at h
      rw [Finset.sum_eq_single f₀] at h
      · simp only [hrankOne_apply, hψVec_self, one_smul] at h
        exact one_ne_zero h
      · intro g _ hgf
        have hne : List.ofFn g ≠ List.ofFn f₀ := fun heq ↦ hgf (List.ofFn_injective heq)
        simp only [hrankOne_apply, hψVec_orth hne, zero_smul, inner_zero_right]
      · intro hf; exact absurd (Finset.mem_univ f₀) hf
  have hQ_norm : ∀ n : ℕ, ‖Q n‖ = 1 := fun n ↦
    hproj_norm_eq_one (hQ_idem n) (hQ_sa n) (hQ_ne0 n)
  let r : ℝ := w₁.re / w₂.re
  have hr_pos : 0 < r := div_pos hw1_pos hw2_pos
  have hr_lt1 : r < 1 := (div_lt_one hw2_pos).mpr hw1_lt_w2
  let term : ℕ → (ω.GNS →L[ℂ] ω.GNS) := fun n ↦ ((r ^ n : ℝ) : ℂ) • Q n
  have hterm_norm : ∀ n : ℕ, ‖term n‖ = r ^ n := fun n ↦ by
    dsimp only [term]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le n), hQ_norm n,
      mul_one]
  have hsumm : Summable term :=
    Summable.of_norm (by simp_rw [hterm_norm]; exact summable_geometric_of_lt_one hr_pos.le hr_lt1)
  let R_D : ω.GNS →L[ℂ] ω.GNS := ∑' n : ℕ, term n
  have hRD_sa : IsSelfAdjoint R_D := by
    have hterm_sa : ∀ n : ℕ, star (term n) = term n := fun n ↦ by
      dsimp only [term]
      rw [star_smul, (hQ_sa n).star_eq, Complex.star_def, Complex.conj_ofReal]
    have hs1 : HasSum term R_D := hsumm.hasSum
    have hs2 : HasSum (fun n ↦ star (term n)) (star R_D) := by
      rw [HasSum]
      simpa only [Function.comp_def, star_sum] using (continuous_star.tendsto R_D).comp hs1
    simp_rw [hterm_sa] at hs2
    exact hs2.unique hs1
  have hRD_comp_Q : ∀ n : ℕ, R_D.comp (Q n) = ((r ^ n : ℝ) : ℂ) • Q n := fun n ↦ by
    have hs1 : HasSum (fun k ↦ (term k).comp (Q n)) (R_D.comp (Q n)) :=
      ((ContinuousLinearMap.compL ℂ ω.GNS ω.GNS ω.GNS).flip (Q n)).hasSum hsumm.hasSum
    have hterm_eq : ∀ k : ℕ, (term k).comp (Q n) =
        if k = n then ((r ^ n : ℝ) : ℂ) • Q n else 0 := fun k ↦ by
      dsimp only [term]
      rw [ContinuousLinearMap.smul_comp]
      by_cases hkn : k = n
      · subst hkn; rw [hQ_idem k, ite_eq_left rfl]
      · rw [hQ_orth hkn, smul_zero, ite_eq_right hkn]
    simp_rw [hterm_eq] at hs1
    exact hs1.unique (hasSum_ite_eq n (((r ^ n : ℝ) : ℂ) • Q n))
  have hRD_Q_norm : ∀ n : ℕ, ‖R_D.comp (Q n)‖ = r ^ n := fun n ↦ by
    rw [hRD_comp_Q n, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le n),
      hQ_norm n, mul_one]
  have hRD_not_surj : ¬ Function.Surjective R_D := by
    refine hnot_surj_approx hRD_sa fun δ hδ ↦ ?_
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
    rcases Metric.tendsto_atTop.mp ht δ hδ with ⟨N, hN⟩
    let f₀ : Fin N → Bool := fun _ ↦ false
    let v : ω.GNS := ψVec (List.ofFn f₀)
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ * ‖v‖ = 1 := by
        have h := congrArg Complex.re (hψVec_self (List.ofFn f₀))
        rw [inner_self_eq_norm_sq_to_K] at h
        simpa [sq] using h
      nlinarith [norm_nonneg v]
    have hQv : Q (N + 1) v = v := by
      dsimp only [Q, v]
      rw [sum_apply, Finset.sum_eq_single f₀]
      · rw [hrankOne_apply, hψVec_self, one_smul]
      · intro g _ hgf
        have hne : List.ofFn g ≠ List.ofFn f₀ := fun h ↦ hgf (List.ofFn_injective h)
        rw [hrankOne_apply, hψVec_orth hne, zero_smul]
      · intro hf; exact absurd (Finset.mem_univ f₀) hf
    have hRDv : R_D v = ((r ^ (N + 1) : ℝ) : ℂ) • v := by
      have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T v) (hRD_comp_Q (N + 1))
      rw [ContinuousLinearMap.comp_apply, smul_apply, hQv] at h
      exact h
    have hr_small : r ^ (N + 1) < δ := by
      have h := hN (N + 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_pos.le _)] at h
      exact h
    exact ⟨v, r ^ (N + 1), hv_norm, pow_nonneg hr_pos.le _, hr_small, hRDv⟩
  have hP1_eq : P₁ = diagProj [false] := by
    simp only [P₁, diagProj, word, sgen, List.foldr_cons, List.foldr_nil,
      Bool.false_eq_true, ↓reduceIte, mul_one]
  have hP1_eVec : ∀ (b : Bool) (tl : List Bool),
      ω.gnsStarAlgHom P₁ (eVec (b :: tl)) = if b then 0 else eVec (b :: tl) := fun b tl ↦ by
    dsimp only [eVec]
    rw [map_smul, B.gnsStarAlgHom_mul_apply, hP1_eq]
    cases b
    · have hp : [false] <+: false :: tl := ⟨tl, rfl⟩
      rw [hdiag_prefix_mul hp, ite_eq_right Bool.false_ne_true]
    · have hnp : ¬ [false] <+: true :: tl := by
        rintro ⟨r, hr⟩
        exact Bool.false_ne_true (List.cons.inj hr).1
      rw [hdiag_prefix_zero (by simp only [List.length_cons, List.length_nil]; omega) hnp,
        map_zero, zero_apply, smul_zero, ite_eq_left rfl]
  have hP1_ψVec : ∀ (b : Bool) (tl : List Bool),
      ω.gnsStarAlgHom P₁ (ψVec (b :: tl)) = if b then 0 else ψVec (b :: tl) := fun b tl ↦ by
    have hlin : ∀ (a c : ℝ) (u v : ω.GNS),
        ω.gnsStarAlgHom P₁ ((a : ℂ) • u - (c : ℂ) • v) =
          (a : ℂ) • ω.gnsStarAlgHom P₁ u - (c : ℂ) • ω.gnsStarAlgHom P₁ v := fun a c u v ↦ by
      rw [map_sub, map_smul, map_smul]
    dsimp only [ψVec]
    rw [hlin, List.cons_append, List.cons_append, hP1_eVec, hP1_eVec]
    cases b <;> simp
  have hcomm_Q2 : B.gnsComm ω (Q 2) P₁ = 0 := by
    ext ξ
    rw [hgnsComm_apply, zero_apply, sub_eq_zero]
    dsimp only [Q]
    simp only [sum_apply, map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hof : List.ofFn f = f 0 :: List.ofFn (fun i : Fin 0 ↦ f i.succ) := List.ofFn_succ
    rw [hrankOne_apply, hrankOne_apply, map_smul, hof, hP1_ψVec]
    have hTP1_sa : IsSelfAdjoint (ω.gnsStarAlgHom P₁) := by
      change star (ω.gnsStarAlgHom P₁) = ω.gnsStarAlgHom P₁
      rw [← map_star, hP₁_proj.2.star_eq]
    rw [hsa_inner_right hTP1_sa, hP1_ψVec]
    cases f 0
    · rw [ite_eq_right Bool.false_ne_true]
    · rw [ite_eq_left rfl, inner_zero_left, zero_smul, smul_zero]
  have hcomm_RDQ2 : B.gnsComm ω (R_D.comp (Q 2)) P₁ = 0 := by
    rw [hRD_comp_Q 2]
    ext ξ
    have h0 := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T ξ) hcomm_Q2
    simp only [hgnsComm_apply, smul_apply, map_smul,
      zero_apply, sub_eq_zero] at h0 ⊢
    rw [h0]
  have hcomm_RD_ne : B.gnsComm ω R_D P₁ ≠ 0 := by
    have hQ0e : Q 0 (eVec []) = eVec [] := by
      dsimp only [Q]; rw [hrankOne_apply, heVec_norm_sq, one_smul]
    have hRDe : R_D (eVec []) = eVec [] := by
      have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (eVec [])) (hRD_comp_Q 0)
      rw [ContinuousLinearMap.comp_apply, smul_apply, hQ0e, pow_zero,
        Complex.ofReal_one, one_smul] at h
      exact h
    have hQ1ψ : Q 1 (ψVec []) = ψVec [] := by
      dsimp only [Q]
      have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f Fin.elim0
      rw [sum_apply, hu, Finset.sum_singleton]
      have hnil : List.ofFn (Fin.elim0 : Fin 0 → Bool) = [] := rfl
      rw [hnil, hrankOne_apply, hψVec_self, one_smul]
    have hRDψ : R_D (ψVec []) = (r : ℂ) • ψVec [] := by
      have h := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS ↦ T (ψVec [])) (hRD_comp_Q 1)
      rw [ContinuousLinearMap.comp_apply, smul_apply, hQ1ψ, pow_one] at h
      exact h
    have hlam_eq : ⟪ψVec [], R_D (ψVec [])⟫_ℂ = (r : ℂ) := by
      rw [hRDψ, inner_smul_right, hψVec_self, mul_one]
    have hlam_ne : ⟪ψVec [], R_D (ψVec [])⟫_ℂ ≠ 1 := by
      rw [hlam_eq]
      intro h1'
      exact hr_lt1.ne (Complex.ofReal_injective (by rw [h1', Complex.ofReal_one]))
    have hP1e : ω.gnsStarAlgHom P₁ (eVec []) = ((Real.sqrt w₁.re : ℝ) : ℂ) • eVec [false] := by
      have h1' : wt [] = 1 := rfl
      have hf : wt [false] = w₁.re := by
        simp only [wt, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ↓reduceIte, mul_one]
      have hmul_nil : diagProj [false] * diagProj [] = diagProj [false] := by
        have hnil : diagProj [] = 1 := by
          simp only [diagProj, word, List.foldr_nil, star_one, mul_one]
        rw [hnil, mul_one]
      dsimp only [eVec]
      rw [h1', hf, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul,
        B.gnsStarAlgHom_mul_apply, hP1_eq, hmul_nil,
        smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hw1_pos).ne',
        Complex.ofReal_one, one_smul]
    have hcross : ⟪ψVec [], ω.gnsStarAlgHom P₁ (eVec [])⟫_ℂ ≠ 0 := by
      rw [hP1e, inner_smul_right]
      dsimp only [ψVec]
      have hne : ([true] : List Bool) ≠ [false] := fun h ↦
        Bool.false_ne_true (List.cons.inj h).1.symm
      have hlen : ([true] : List Bool).length = ([false] : List Bool).length := rfl
      rw [hinner_lin, List.nil_append, List.nil_append, heVec_norm_sq, heVec_orth hlen hne]
      simp only [mul_one, mul_zero, sub_zero]
      rw [← Complex.ofReal_mul]
      exact Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hw1_pos)
        (Real.sqrt_pos.mpr hw2_pos)).ne'
    exact hcomm_ne_eig hRD_sa hRDe (by rw [hlam_eq]; exact hRDψ) hlam_ne hcross
  refine ⟨s₁, s₂, P₁, ω, Q 0, Q 1, Q 2, R_D, h1, h2, hsum, hP₁_proj, rfl, hω1, hωfix,
    hw1_pos, hw1_lt_w2,
    hQ_idem 0, hQ_sa 0, hQ_idem 1, hQ_sa 1, hQ_idem 2, hQ_sa 2,
    hQ_orth (m := 0) (n := 1) (by decide), hQ_orth (m := 0) (n := 2) (by decide),
    hQ_orth (m := 1) (n := 2) (by decide),
    hRD_sa, hRD_not_surj, ?_, ?_, ?_, ?_, ?_, ?_, hcomm_Q2, hcomm_RDQ2, hcomm_RD_ne⟩
  · rw [hRD_Q_norm 2]; exact pow_pos hr_pos 2
  · rw [hRD_Q_norm 2, hRD_Q_norm 1]; nlinarith
  · rw [hRD_Q_norm 1, hRD_Q_norm 0, pow_one, pow_zero]; exact hr_lt1
  · rw [hRD_Q_norm 0, pow_zero]
  · rw [hRD_Q_norm 1, pow_one]
  · rw [hRD_Q_norm 2, hRD_Q_norm 1, pow_two, pow_one]

/-- Every `BoundedSystem` admits a Christensen–Ivan spectral triple with positive spectral dimension
`d = B.spectralDim s₁ s₂ ω`, critical `p`-summability balance
`log ‖s₁ + s₂‖² + d * log ‖R_D.comp Q₁‖ = 0`, and supercritical decay at `d + 1`. -/
theorem exists_christensen_ivan_spectral_dimension_witness :
    ∃ (s₁ s₂ P₁ : B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ)
      (Q₀ Q₁ Q₂ R_D : ω.GNS →L[ℂ] ω.GNS),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection P₁ ∧ P₁ = s₁ * star s₁ ∧
      ω 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      0 < (ω (s₁ * star s₁)).re ∧
      (ω (s₁ * star s₁)).re < (ω (s₂ * star s₂)).re ∧
      Q₀.comp Q₀ = Q₀ ∧ IsSelfAdjoint Q₀ ∧
      Q₁.comp Q₁ = Q₁ ∧ IsSelfAdjoint Q₁ ∧
      Q₂.comp Q₂ = Q₂ ∧ IsSelfAdjoint Q₂ ∧
      Q₀.comp Q₁ = 0 ∧ Q₀.comp Q₂ = 0 ∧ Q₁.comp Q₂ = 0 ∧
      IsSelfAdjoint R_D ∧
      ¬ Function.Surjective R_D ∧
      0 < ‖R_D.comp Q₂‖ ∧
      ‖R_D.comp Q₂‖ < ‖R_D.comp Q₁‖ ∧
      ‖R_D.comp Q₁‖ < ‖R_D.comp Q₀‖ ∧
      ‖R_D.comp Q₀‖ = 1 ∧
      ‖R_D.comp Q₂‖ = ‖R_D.comp Q₁‖ * ‖R_D.comp Q₁‖ ∧
      B.gnsComm ω Q₂ P₁ = 0 ∧
      B.gnsComm ω (R_D.comp Q₂) P₁ = 0 ∧
      B.gnsComm ω R_D P₁ ≠ 0 ∧
      0 < B.spectralDim s₁ s₂ ω ∧
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        B.spectralDim s₁ s₂ ω * Real.log ‖R_D.comp Q₁‖ = 0 ∧
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        (B.spectralDim s₁ s₂ ω + 1) * Real.log ‖R_D.comp Q₁‖ < 0 := by
  rcases B.exists_christensen_ivan_spectral_triple_witness with
    ⟨s₁, s₂, P₁, ω, Q₀, Q₁, Q₂, R_D, h1, h2, hsum, hP₁, hP₁_eq, hω1, hωfix, hw1, hw12,
      hQ0i, hQ0s, hQ1i, hQ1s, hQ2i, hQ2s, h01, h02, h12, hRDs, hnsurj,
      hn2p, hn21, hn10, hn0, hn1_eq, hn2_sq, hcq2, hcrdq2, hcrdne⟩
  have hd_pos : 0 < B.spectralDim s₁ s₂ ω := B.spectralDim_pos h1 h2 hsum hw1 hw12
  have hden_pos : 0 < Real.log ((ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re) :=
    Real.log_pos ((one_lt_div hw1).mpr hw12)
  have hlog_Q1 :
      Real.log ‖R_D.comp Q₁‖ = -Real.log ((ω (s₂ * star s₂)).re / (ω (s₁ * star s₁)).re) := by
    rw [hn1_eq, ← inv_div (ω (s₂ * star s₂)).re (ω (s₁ * star s₁)).re, Real.log_inv]
  have hcrit :
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        B.spectralDim s₁ s₂ ω * Real.log ‖R_D.comp Q₁‖ = 0 := by
    rw [spectralDim, hlog_Q1]
    field_simp [hden_pos.ne']
    ring
  have hsuper :
      Real.log (‖s₁ + s₂‖ * ‖s₁ + s₂‖) +
        (B.spectralDim s₁ s₂ ω + 1) * Real.log ‖R_D.comp Q₁‖ < 0 := by
    have hneg : Real.log ‖R_D.comp Q₁‖ < 0 := by rw [hlog_Q1]; linarith
    linarith
  exact ⟨s₁, s₂, P₁, ω, Q₀, Q₁, Q₂, R_D, h1, h2, hsum, hP₁, hP₁_eq, hω1, hωfix, hw1, hw12,
    hQ0i, hQ0s, hQ1i, hQ1s, hQ2i, hQ2s, h01, h02, h12, hRDs, hnsurj,
    hn2p, hn21, hn10, hn0, hn2_sq, hcq2, hcrdq2, hcrdne, hd_pos, hcrit, hsuper⟩

end ChristensenIvan

end BoundedSystem
