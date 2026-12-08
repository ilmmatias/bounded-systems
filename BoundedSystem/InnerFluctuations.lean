module

public import BoundedSystem.DoobSchur
public import BoundedSystem.Entropy
public import BoundedSystem.SpectralTriple

/-!
This module defines resolvent-form Connes inner fluctuations, a `ℤ₂`-invariant Higgs double-well
potential, and a projection free-energy variational principle, and constructs inner fluctuations
with resolvent-dressed back-reaction on a `BoundedSystem`:

- Resolvent-form Connes inner fluctuations (`connesFluctResolvent`), inhomogeneous unitary gauge
  transformations (`connesGaugeTransform`), GNS anticommutators (`gnsAnticomm`), and the Higgs
  double-well potential (`higgsPotential`) obeying second resolvent identities, `*-derivation`
  closure of bounded resolvent commutators, unitary gauge covariance, odd-fluctuation parity
  conjugation, and `gnsIntertwiner` automorphism covariance.
- Projection free-energy functional `projectionFreeEnergy` built from `projectionEntropy` and
  characterizing its minimizer on any nontrivial projection
  (`exists_projectionFreeEnergy_minimizer`).
- GNS spectral-gap inner-fluctuation back-reaction
  (`exists_full_gns_inner_fluctuation_backreaction_witness`) and combined free-energy, Doob-Schur
  diffusion, and inner-fluctuation witness (`exists_doob_schur_inner_fluctuation_witness`).
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

section InnerFluctuationLaws

/-- Resolvent-form Connes inner fluctuation `R_{D + A} = R_D ∘ (1 + A ∘ R_D)⁻¹` of a bounded
resolvent `R_D` by a bounded operator `A : ω.GNS →L[ℂ] ω.GNS`. -/
noncomputable def connesFluctResolvent (ω : B.Alg →ₚ[ℂ] ℂ)
    (R_D A : ω.GNS →L[ℂ] ω.GNS) : ω.GNS →L[ℂ] ω.GNS :=
  R_D.comp (Ring.inverse (1 + A.comp R_D))

/-- Inhomogeneous Connes unitary gauge transformation `A^u = U A U* + U [D, U*]` of a bounded inner
fluctuation `A` using `C_uStar = [D, U*]`. -/
noncomputable def connesGaugeTransform (ω : B.Alg →ₚ[ℂ] ℂ)
    (U C_uStar A : ω.GNS →L[ℂ] ω.GNS) : ω.GNS →L[ℂ] ω.GNS :=
  (U.comp A).comp (star U) + U.comp C_uStar

/-- Zero inner fluctuation leaves `R_D` unchanged. -/
theorem connesFluctResolvent_gnsStarAlgHom_zero (ω : B.Alg →ₚ[ℂ] ℂ) (r : B.Alg) :
    B.connesFluctResolvent ω (ω.gnsStarAlgHom r) 0 = ω.gnsStarAlgHom r := by
  unfold connesFluctResolvent
  rw [ContinuousLinearMap.zero_comp, add_zero, Ring.inverse_one]
  ext v; rfl

/-- Anticommutator `{T, π_ω(a)}` of a bounded operator `T : ω.GNS →L[ℂ] ω.GNS` with the GNS
representation of `a : B.Alg`. -/
noncomputable def gnsAnticomm (ω : B.Alg →ₚ[ℂ] ℂ) (T : ω.GNS →L[ℂ] ω.GNS) (a : B.Alg) :
    ω.GNS →L[ℂ] ω.GNS :=
  T.comp (ω.gnsStarAlgHom a) + (ω.gnsStarAlgHom a).comp T

/-- Fluctuation potential `‖‖R_{D + Φ} Ω_ω‖ - ‖R_D Ω_ω‖‖` measuring the cyclic-vector resolvent norm
shift under an inner fluctuation `Φ`. -/
noncomputable def higgsPotential (ω : B.Alg →ₚ[ℂ] ℂ)
    (R_D Φ : ω.GNS →L[ℂ] ω.GNS) : ℝ :=
  ‖‖B.connesFluctResolvent ω R_D Φ (gnsCyclicVector ω)‖ - ‖R_D (gnsCyclicVector ω)‖‖

end InnerFluctuationLaws

section FreeEnergyVariationalPrinciple

/-- Helmholtz free-energy functional `F_ρ(φ) = modularBeta P ρ * (φ P).re - projectionEntropy φ P`
at the inverse temperature `modularBeta P ρ` of a reference state `ρ`. -/
noncomputable def projectionFreeEnergy (ρ : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg)
    (φ : B.Alg →ₚ[ℂ] ℂ) : ℝ :=
  B.modularBeta P ρ * (φ P).re - projectionEntropy φ P

/-- `projectionFreeEnergy` is covariant under `*-algebra` automorphisms `Φ`. -/
theorem projectionFreeEnergy_aut (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ρ : B.Alg →ₚ[ℂ] ℂ) (P : B.Alg)
    (φ : B.Alg →ₚ[ℂ] ℂ) :
    B.projectionFreeEnergy (pullbackPosMap Φ.toStarAlgHom ρ) P
        (pullbackPosMap Φ.toStarAlgHom φ) =
      B.projectionFreeEnergy ρ (Φ P) φ := by
  simp only [projectionFreeEnergy, modularBeta_aut, projectionEntropy, pullbackPosMap_apply,
    StarAlgEquiv.toStarAlgHom_apply, map_sub, map_one]

/-- For any projection `P` and asymmetric reference state `ρ` (`0 < (ρ P).re < (ρ (1 - P)).re`), `ρ`
minimizes `projectionFreeEnergy ρ P` over all states `φ` of `B.Alg`, with equality iff `φ P = ρ P`,
and lower free energy than every balanced state `φ P = φ (1 - P)`. -/
theorem projectionFreeEnergy_minimizer {P : B.Alg} (hP : IsProjection P)
    {ρ : B.Alg →ₚ[ℂ] ℂ} (hρ1 : ρ 1 = 1)
    (hwP_pos : 0 < (ρ P).re) (hwP_lt : (ρ P).re < (ρ (1 - P)).re)
    (hwQ_lt1 : (ρ (1 - P)).re < 1) :
    (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
      B.projectionFreeEnergy ρ P ρ ≤ B.projectionFreeEnergy ρ P φ ∧
      (B.projectionFreeEnergy ρ P φ = B.projectionFreeEnergy ρ P ρ ↔ φ P = ρ P)) ∧
    (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → φ P = φ (1 - P) →
      B.projectionFreeEnergy ρ P ρ < B.projectionFreeEnergy ρ P φ) := by
  let Q : B.Alg := 1 - P
  have hQ : IsProjection Q := hP.complement
  have hP_nonneg : (0 : B.Alg) ≤ P := by rw [← hP.1]; exact star_mul_self_nonneg P
  have hQ_nonneg : (0 : B.Alg) ≤ Q := by rw [← hQ.1]; exact star_mul_self_nonneg Q
  set wP : ℝ := (ρ P).re
  set wQ : ℝ := (ρ (1 - P)).re
  have hwQ_pos : 0 < wQ := lt_trans hwP_pos hwP_lt
  have hw_sum : wP + wQ = 1 := by
    dsimp only [wP, wQ]
    rw [map_sub, hρ1, Complex.sub_re, Complex.one_re]; ring
  have hwP_lt1 : wP < 1 := lt_trans hwP_lt hwQ_lt1
  have hρP_real : ρ P = (wP : ℂ) := by
    have hnn := Complex.le_def.mp (posMap_nonneg ρ hP_nonneg)
    exact Complex.ext rfl (by simp [hnn.2.symm])
  have hβ_log : B.modularBeta P ρ = Real.log wQ - Real.log wP := by
    rw [modularBeta, Real.log_div hwQ_pos.ne' hwP_pos.ne']
  have hstate_wts : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
      0 ≤ (φ P).re ∧ 0 ≤ 1 - (φ P).re ∧ φ P = ((φ P).re : ℂ) := fun φ hφ1 ↦ by
    have hPnn := Complex.le_def.mp (posMap_nonneg φ hP_nonneg)
    have hQnn := Complex.le_def.mp (posMap_nonneg φ hQ_nonneg)
    change 0 ≤ (φ (1 - P)).re ∧ _ at hQnn
    rw [map_sub, hφ1, Complex.sub_re, Complex.one_re] at hQnn
    exact ⟨hPnn.1, hQnn.1, Complex.ext rfl (by simp [hPnn.2.symm])⟩
  have hF_eval : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), φ 1 = 1 →
      B.projectionFreeEnergy ρ P φ =
        B.modularBeta P ρ * (φ P).re + (φ P).re * Real.log (φ P).re +
          (1 - (φ P).re) * Real.log (1 - (φ P).re) := fun φ hφ1 ↦ by
    have hQre : (φ (1 - P)).re = 1 - (φ P).re := by
      rw [map_sub, hφ1, Complex.sub_re, Complex.one_re]
    dsimp only [projectionFreeEnergy, projectionEntropy]
    rw [hQre]
    ring
  have hF_ρ : B.projectionFreeEnergy ρ P ρ = Real.log wQ := by
    rw [hF_eval ρ hρ1, show 1 - wP = wQ by linarith only [hw_sum], hβ_log]
    calc (Real.log wQ - Real.log wP) * wP + wP * Real.log wP + wQ * Real.log wQ
        = (wP + wQ) * Real.log wQ := by ring
      _ = Real.log wQ := by rw [hw_sum, one_mul]
  have hvar : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
      B.projectionFreeEnergy ρ P ρ ≤ B.projectionFreeEnergy ρ P φ ∧
      (B.projectionFreeEnergy ρ P φ = B.projectionFreeEnergy ρ P ρ ↔ φ P = ρ P) := by
    intro φ hφ1
    rcases hstate_wts φ hφ1 with ⟨hp_nn, hq_nn, hφP_real⟩
    set p : ℝ := (φ P).re
    set q : ℝ := 1 - p
    have hpq_sum : p + q = 1 := by dsimp only [q]; ring
    have hdiff : B.projectionFreeEnergy ρ P φ - B.projectionFreeEnergy ρ P ρ =
        p * (Real.log p - Real.log wP) + q * (Real.log q - Real.log wQ) := by
      rw [hF_eval φ hφ1, hF_ρ, hβ_log]
      change (Real.log wQ - Real.log wP) * p + p * Real.log p + q * Real.log q - Real.log wQ = _
      have h1' : (p + q) * Real.log wQ = Real.log wQ := by rw [hpq_sum, one_mul]
      linarith only [h1']
    have hstrict : p ≠ wP →
        B.projectionFreeEnergy ρ P ρ < B.projectionFreeEnergy ρ P φ := fun hne ↦ by
      rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
      · have hq1 : q = 1 := by linarith only [hp0, hpq_sum]
        have hlt : Real.log wQ < 0 := Real.log_neg hwQ_pos hwQ_lt1
        rw [← sub_pos, hdiff, ← hp0, hq1, zero_mul, zero_add, one_mul, Real.log_one, zero_sub]
        linarith only [hlt]
      · rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
        · have hp1 : p = 1 := by linarith only [hq0, hpq_sum]
          have hlt : Real.log wP < 0 := Real.log_neg hwP_pos hwP_lt1
          rw [← sub_pos, hdiff, hp1, ← hq0, zero_mul, add_zero, one_mul, Real.log_one, zero_sub]
          linarith only [hlt]
        · have h1_lt : Real.log (wP / p) < wP / p - 1 :=
            Real.log_lt_sub_one_of_pos (div_pos hwP_pos hp_pos) (fun heq ↦
              hne (((div_eq_one_iff_eq hp_pos.ne').mp heq).symm))
          have h2_le : Real.log (wQ / q) ≤ wQ / q - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hwQ_pos hq_pos)
          have hmP : p * Real.log (wP / p) < wP - p := by
            have h' := mul_lt_mul_of_pos_left h1_lt hp_pos
            have heq : p * (wP / p - 1) = wP - p := by field_simp [hp_pos.ne']
            linarith only [h', heq]
          have hmQ : q * Real.log (wQ / q) ≤ wQ - q := by
            have h' := mul_le_mul_of_nonneg_left h2_le hq_pos.le
            have heq : q * (wQ / q - 1) = wQ - q := by field_simp [hq_pos.ne']
            linarith only [h', heq]
          have hrewP : p * (Real.log p - Real.log wP) = -(p * Real.log (wP / p)) := by
            rw [Real.log_div hwP_pos.ne' hp_pos.ne']; ring
          have hrewQ : q * (Real.log q - Real.log wQ) = -(q * Real.log (wQ / q)) := by
            rw [Real.log_div hwQ_pos.ne' hq_pos.ne']; ring
          rw [← sub_pos, hdiff, hrewP, hrewQ]
          linarith only [hmP, hmQ, hw_sum, hpq_sum]
    have hle : B.projectionFreeEnergy ρ P ρ ≤ B.projectionFreeEnergy ρ P φ := by
      by_cases heq : p = wP
      · have hq_eq : q = wQ := by linarith only [heq, hpq_sum, hw_sum]
        have hzero : B.projectionFreeEnergy ρ P φ - B.projectionFreeEnergy ρ P ρ = 0 := by
          rw [hdiff, heq, hq_eq, sub_self, sub_self, mul_zero, mul_zero, add_zero]
        linarith only [hzero]
      · exact (hstrict heq).le
    refine ⟨hle, ⟨fun hFeq ↦ ?_, fun hP_eq ↦ ?_⟩⟩
    · have hp_eq : p = wP := by
        by_contra hne
        exact (hstrict hne).ne' hFeq
      rw [hφP_real, hρP_real, hp_eq]
    · have hp_eq : p = wP := by dsimp only [p, wP]; rw [hP_eq]
      have hq_eq : q = wQ := by linarith only [hp_eq, hpq_sum, hw_sum]
      have hzero : B.projectionFreeEnergy ρ P φ - B.projectionFreeEnergy ρ P ρ = 0 := by
        rw [hdiff, hp_eq, hq_eq, sub_self, sub_self, mul_zero, mul_zero, add_zero]
      linarith only [hzero]
  have hsymm : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → φ P = φ (1 - P) →
      B.projectionFreeEnergy ρ P ρ < B.projectionFreeEnergy ρ P φ := by
    intro φ hφ1 hsym
    have hne : φ P ≠ ρ P := fun heq ↦ by
      have hre := congrArg Complex.re hsym
      rw [map_sub, hφ1, Complex.sub_re, Complex.one_re, heq] at hre
      linarith only [hre, hw_sum, hwP_lt]
    exact lt_of_le_of_ne (hvar φ hφ1).1 (fun heq ↦ hne ((hvar φ hφ1).2.mp heq.symm))
  exact ⟨hvar, hsymm⟩

/-- For any nontrivial projection `P`, there exists an asymmetric state `ω` with
`0 < modularBeta P ω` minimizing `projectionFreeEnergy ω P` over all states `φ` of `B.Alg`. -/
theorem exists_projectionFreeEnergy_minimizer {P : B.Alg}
    (hP : IsProjection P) (hZero : P ≠ 0) (hOne : P ≠ 1) :
    ∃ ω : B.Alg →ₚ[ℂ] ℂ,
      ω 1 = 1 ∧
      0 < (ω P).re ∧
      (ω P).re < (ω (1 - P)).re ∧
      (ω (1 - P)).re < 1 ∧
      0 < B.modularBeta P ω ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
        B.projectionFreeEnergy ω P ω ≤ B.projectionFreeEnergy ω P φ ∧
        (B.projectionFreeEnergy ω P φ = B.projectionFreeEnergy ω P ω ↔ φ P = ω P)) ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → φ P = φ (1 - P) →
        B.projectionFreeEnergy ω P ω < B.projectionFreeEnergy ω P φ) := by
  let wP : ℝ := 1 / 4
  let wQ : ℝ := 3 / 4
  have hwP_pos : 0 < wP := by norm_num
  have hwQ_pos : 0 < wQ := by norm_num
  have hw_sum : wP + wQ = 1 := by norm_num
  have hwP_lt_wQ : wP < wQ := by norm_num
  have hwQ_lt1 : wQ < 1 := by norm_num
  let Q : B.Alg := 1 - P
  have hQ : IsProjection Q := hP.complement
  have hQ0 : Q ≠ 0 := fun h0 ↦ hOne (sub_eq_zero.mp h0).symm
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hQsq : Q * Q = Q := by simpa only [hQ.2.star_eq] using hQ.1
  have hQP : Q * P = 0 := by dsimp only [Q]; rw [sub_mul, one_mul, hPsq, sub_self]
  rcases B.exists_state with ⟨φb, _, hφb_faith⟩
  have hφb_proj : ∀ R : B.Alg, IsProjection R → R ≠ 0 →
      0 < (φb R).re ∧ φb R = ((φb R).re : ℂ) := fun R hR hR0 ↦ by
    have hmul : star R * R = R := hR.1
    have hR_nn : (0 : B.Alg) ≤ R := by rw [← hmul]; exact star_mul_self_nonneg R
    have hnn := Complex.le_def.mp (posMap_nonneg φb hR_nn)
    have hreal : φb R = ((φb R).re : ℂ) := Complex.ext rfl (by simp [hnn.2.symm])
    have hne : φb R ≠ 0 := fun h0 ↦ hR0 (hφb_faith R (by rw [hmul]; exact h0))
    have hre_ne : (φb R).re ≠ 0 := fun h0 ↦ hne (by rw [hreal, h0, Complex.ofReal_zero])
    exact ⟨lt_of_le_of_ne hnn.1 hre_ne.symm, hreal⟩
  rcases hφb_proj P hP hZero with ⟨hφP_pos, hφP_real⟩
  rcases hφb_proj Q hQ hQ0 with ⟨hφQ_pos, hφQ_real⟩
  let cP : ℝ := wP * (φb P).re⁻¹
  let cQ : ℝ := wQ * (φb Q).re⁻¹
  have hcP_pos : 0 < cP := mul_pos hwP_pos (inv_pos.mpr hφP_pos)
  have hcQ_pos : 0 < cQ := mul_pos hwQ_pos (inv_pos.mpr hφQ_pos)
  let ω : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ (cP : ℂ) * φb (P * x * P) + (cQ : ℂ) * φb (Q * x * Q)
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, map_add]; ring
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := fun x y hxy ↦ by
        have hconj : ∀ (R : B.Alg), IsProjection R → ∀ p : B.Alg,
            p ∈ AddSubmonoid.closure (Set.range fun a : B.Alg ↦ star a * a) →
            (0 : B.Alg) ≤ R * p * R := fun R hR p hp ↦ by
          induction hp using AddSubmonoid.closure_induction with
          | mem _ ha =>
            rcases ha with ⟨a, rfl⟩
            have heq : R * (star a * a) * R = star (a * R) * (a * R) := by
              rw [star_mul, hR.2.star_eq]; simp only [mul_assoc]
            rw [heq]; exact star_mul_self_nonneg _
          | zero => simp
          | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_nonneg ha hb
        have hscale : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → (0 : ℂ) ≤ z → (0 : ℂ) ≤ (r : ℂ) * z := by
          intro r z hr hz
          rw [Complex.le_def] at hz ⊢
          refine ⟨?_, ?_⟩
          · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact mul_nonneg hr hz.1
          · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hz.2,
              Complex.zero_im, mul_zero]
        rw [StarOrderedRing.le_iff] at hxy
        rcases hxy with ⟨p, hp, rfl⟩
        change (cP : ℂ) * φb (P * x * P) + (cQ : ℂ) * φb (Q * x * Q) ≤
          (cP : ℂ) * φb (P * (x + p) * P) + (cQ : ℂ) * φb (Q * (x + p) * Q)
        have hsplit :
            (cP : ℂ) * φb (P * (x + p) * P) + (cQ : ℂ) * φb (Q * (x + p) * Q) =
            ((cP : ℂ) * φb (P * x * P) + (cQ : ℂ) * φb (Q * x * Q)) +
              ((cP : ℂ) * φb (P * p * P) + (cQ : ℂ) * φb (Q * p * Q)) := by
          simp only [mul_add, add_mul, map_add]; ring
        rw [hsplit]
        exact le_add_of_nonneg_right (add_nonneg
          (hscale cP _ hcP_pos.le (posMap_nonneg φb (hconj P hP p hp)))
          (hscale cQ _ hcQ_pos.le (posMap_nonneg φb (hconj Q hQ p hp)))) }
  have hcP_mul : (cP : ℂ) * φb P = (wP : ℂ) := by
    rw [hφP_real, ← Complex.ofReal_mul]
    congr 1; dsimp only [cP]; field_simp [hφP_pos.ne']
  have hcQ_mul : (cQ : ℂ) * φb Q = (wQ : ℂ) := by
    rw [hφQ_real, ← Complex.ofReal_mul]
    congr 1; dsimp only [cQ]; field_simp [hφQ_pos.ne']
  have hω1 : ω 1 = 1 := by
    change (cP : ℂ) * φb (P * 1 * P) + (cQ : ℂ) * φb (Q * 1 * Q) = 1
    rw [mul_one, mul_one, hPsq, hQsq, hcP_mul, hcQ_mul,
      ← Complex.ofReal_add, hw_sum, Complex.ofReal_one]
  have hωP : ω P = (wP : ℂ) := by
    change (cP : ℂ) * φb (P * P * P) + (cQ : ℂ) * φb (Q * P * Q) = (wP : ℂ)
    rw [hPsq, hPsq, hQP, zero_mul, map_zero, mul_zero, add_zero, hcP_mul]
  have hωQ : ω (1 - P) = (wQ : ℂ) := by
    rw [map_sub, hω1, hωP, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1; linarith only [hw_sum]
  have hωP_re : (ω P).re = wP := by rw [hωP, Complex.ofReal_re]
  have hωQ_re : (ω (1 - P)).re = wQ := by rw [hωQ, Complex.ofReal_re]
  have hωP_pos' : 0 < (ω P).re := by rw [hωP_re]; exact hwP_pos
  have hωP_lt' : (ω P).re < (ω (1 - P)).re := by rw [hωP_re, hωQ_re]; exact hwP_lt_wQ
  have hωQ_lt1' : (ω (1 - P)).re < 1 := by rw [hωQ_re]; exact hwQ_lt1
  rcases B.projectionFreeEnergy_minimizer hP hω1 hωP_pos' hωP_lt' hωQ_lt1' with ⟨hvar, hsymm⟩
  exact ⟨ω, hω1, hωP_pos', hωP_lt', hωQ_lt1', B.modularBeta_pos hωP_pos' hωP_lt', hvar, hsymm⟩

end FreeEnergyVariationalPrinciple

section InnerFluctuationsAndBackReaction

/-- `B` admits an asymmetric RG-fixed state `ω` and a spectral-gap GNS triple `(P_Ω, R_D, C)`
carrying a pure-gauge unitary fluctuation `U C_u` (`‖R_{D + U C_u}‖ = ‖R_D‖ = 1`), a curved
self-adjoint 1-form `A` with `⟪Ω_ω, A Ω_ω⟫.re < 0`, `‖R_D‖ < ‖R_{D + A}‖`, and unitary gauge
covariance `R_{D + A^u} = U R_{D + A} U*`, and resolvent-dressed state `ψ_A = resolventState ω R_A`
shifting projection weights, increasing `spectralDim`, and lowering `modularBeta`. -/
theorem exists_full_gns_inner_fluctuation_backreaction_witness :
    ∃ (ω ψ_A : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg)
      (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg)
      (P_Ω R_D R_A U C_u A M : ω.GNS →L[ℂ] ω.GNS),
      ω 1 = 1 ∧
      ¬ Function.Surjective α ∧
      E 1 = 1 ∧ posMapEndComp E (starAlgHomPosMap α) = starAlgHomPosMap (StarAlgHom.id ℂ B.Alg) ∧
      B.rgPullback E ω = ω ∧
      1 < (ω (T 1)).re ∧ (ψ_A (T 1)).re = (ω (T 1)).re ∧
      T ≠ (ω (T 1)) • (1 : B.Alg →L[ℂ] B.Alg) ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      0 < (ω P).re ∧ (ω P).re < (ω (1 - P)).re ∧ (ω (1 - P)).re < 1 ∧
      IsSelfAdjoint R_D ∧
      Function.Injective R_D ∧
      R_D (gnsCyclicVector ω) = gnsCyclicVector ω ∧
      B.resolventState ω R_D = ω ∧
      ‖R_D‖ = 1 ∧
      (star P_Ω).comp P_Ω = P_Ω ∧ IsSelfAdjoint P_Ω ∧ R_D.comp P_Ω = P_Ω ∧
      IsSelfAdjoint U ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -(R_D.comp U - U.comp R_D) ∧
      B.connesFluctResolvent ω R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (U.comp C_u)‖ = ‖R_D‖ ∧
      IsSelfAdjoint A ∧
      M.comp (1 + A.comp R_D) = 1 ∧
      (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧
      Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A).comp R_A) ∧
      R_A - R_D = -((R_A.comp A).comp R_D) ∧
      (⟪gnsCyclicVector ω, A (gnsCyclicVector ω)⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A) =
        (U.comp R_A).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A)‖ = ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧
      ψ_A 1 = 1 ∧
      ψ_A ≠ ω ∧
      (ω P).re < (ψ_A P).re ∧
      (ψ_A P).re < (ψ_A (1 - P)).re ∧
      (ψ_A (1 - P)).re < (ω (1 - P)).re ∧
      0 < B.spectralDim T P ω ∧
      B.spectralDim T P ω < B.spectralDim T P ψ_A ∧
      0 < B.modularBeta P ψ_A ∧
      B.modularBeta P ψ_A < B.modularBeta P ω := by
  rcases B.exists_asymmetric_rg_flow_witness with
    ⟨ω, _, α, E, T₀, P, hω1, _, _, hα_ns, hE1, hE_left, _, hω_fix,
      hT₀_ω, hP, hP0, hP1, hωP_pos, hωP_lt, hωQ_lt, _, _⟩
  have hPP' : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hPQ' : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP', sub_self]
  have hQP' : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP', sub_self]
  have hQQ' : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, hQP', sub_zero]
  let pin : B.Alg →L[ℂ] B.Alg :=
    (leftMulCLM P).comp (rightMulCLM P) + (leftMulCLM (1 - P)).comp (rightMulCLM (1 - P))
  let T : B.Alg →L[ℂ] B.Alg := ((ω (T₀ 1)).re : ℂ) • pin
  have hT1_eq : T 1 = ((ω (T₀ 1)).re : ℂ) • (1 : B.Alg) := by
    change ((ω (T₀ 1)).re : ℂ) • (P * (1 * P) + (1 - P) * (1 * (1 - P))) = _
    rw [one_mul, one_mul, hPP', hQQ', add_sub_cancel]
  have hT_ω_val : ω (T 1) = ((ω (T₀ 1)).re : ℂ) := by
    rw [hT1_eq, map_smul, hω1, smul_eq_mul, mul_one]
  have hT_ω : (ω (T 1)).re = (ω (T₀ 1)).re := by rw [hT_ω_val, Complex.ofReal_re]
  have hT_norm : 1 < (ω (T 1)).re := by rwa [hT_ω]
  have hT_nonscalar : T ≠ (ω (T 1)) • (1 : B.Alg →L[ℂ] B.Alg) := by
    intro heq
    have hne : ((ω (T₀ 1)).re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith : (ω (T₀ 1)).re ≠ 0)
    have hcomm : ∀ y : B.Alg, Commute P y := fun y ↦ by
      have heval := congrArg (fun op : B.Alg →L[ℂ] B.Alg ↦ op y) heq
      change ((ω (T₀ 1)).re : ℂ) • (P * (y * P) + (1 - P) * (y * (1 - P))) = (ω (T 1)) • y at heval
      rw [hT_ω_val] at heval
      have hsub : ((ω (T₀ 1)).re : ℂ) • (P * (y * P) + (1 - P) * (y * (1 - P)) - y) = 0 := by
        rw [smul_sub, heval, sub_self]
      have hpin : P * (y * P) + (1 - P) * (y * (1 - P)) = y :=
        sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hne)
      have hL : P * y = P * (y * P) := by
        calc P * y = P * (P * (y * P) + (1 - P) * (y * (1 - P))) := by rw [hpin]
          _ = P * (P * (y * P)) + P * ((1 - P) * (y * (1 - P))) := mul_add _ _ _
          _ = P * (y * P) := by
            rw [← mul_assoc P P, hPP', ← mul_assoc P (1 - P), hPQ', zero_mul, add_zero]
      have hR : y * P = P * (y * P) := by
        calc y * P = (P * (y * P) + (1 - P) * (y * (1 - P))) * P := by rw [hpin]
          _ = P * (y * P) * P + (1 - P) * (y * (1 - P)) * P := add_mul _ _ _
          _ = P * (y * P) := by
            rw [mul_assoc P (y * P) P, mul_assoc y P P, hPP',
              mul_assoc (1 - P) (y * (1 - P)) P, mul_assoc y (1 - P) P, hQP', mul_zero,
              mul_zero, add_zero]
      exact hL.trans hR.symm
    have had0 : adOp P = 0 := by
      ext y; change P * y - y * P = 0; exact sub_eq_zero.mpr (hcomm y)
    rcases B.isProjection_eq_zero_or_one_of_commute hP had0 with rfl | rfl
    · exact hP0 rfl
    · exact hP1 rfl
  let u : B.Alg := P - (1 - P)
  have hu_star : star u = u := by
    dsimp only [u]
    rw [star_sub, star_sub, star_one, hP.2.star_eq]
  have hu_sq : star u * u = 1 := by
    rw [hu_star]; dsimp only [u]
    have hPP : P * P = P := by simpa only [hP.2.star_eq] using hP.1
    have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
    have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, hQP, sub_zero]
    rw [sub_mul, mul_sub P, mul_sub (1 - P), hPP, hPQ, hQP, hQQ]
    abel
  rcases exists_gns_spectral_gap_inner_fluctuation (ω := ω) (P := P) (u := u)
      hω1 hP.1 hP.2 hωP_pos hωP_lt hu_star hu_sq with
    ⟨P_Ω, R_D, R_A, A, M, C, hPΩ_i, hPΩ_s, _, hRD_sa, hRD_inj, hRD_Ω, hRD_norm, hRD_PΩ,
      hC_id, hU1, hU2, hpg1, hpg2, hA_sa, hM_L, hM_R, hRA_eq, hRA_sa, hRA_inj,
      hres_r, hres_l, hA_vac_neg, hRD_lt_RA, hgauge1, hgauge2,
      hψA1, hψA_p_gt, hψA_p_lt_q, hψA_q_lt⟩
  have hRD_state : B.resolventState ω R_D = ω := by
    change R_D (gnsCyclicVector ω) = gnsCyclicVector ω at hRD_Ω
    ext a
    change ⟪((‖R_D (gnsCyclicVector ω)‖ : ℝ) : ℂ)⁻¹ • R_D (gnsCyclicVector ω),
      ω.gnsStarAlgHom a (((‖R_D (gnsCyclicVector ω)‖ : ℝ) : ℂ)⁻¹ • R_D (gnsCyclicVector ω))⟫_ℂ =
      ω a
    rw [hRD_Ω, gns_cyclicVector_norm_eq_one ω hω1, Complex.ofReal_one, inv_one, one_smul,
      gns_expectation ω a]
  let ψ_A : B.Alg →ₚ[ℂ] ℂ := B.resolventState ω R_A
  change ψ_A 1 = 1 at hψA1
  change (ω P).re < (ψ_A P).re at hψA_p_gt
  change (ψ_A P).re < (ψ_A (1 - P)).re at hψA_p_lt_q
  change (ψ_A (1 - P)).re < (ω (1 - P)).re at hψA_q_lt
  have hT_eq : (ψ_A (T 1)).re = (ω (T 1)).re := by
    rw [hT_ω, hT1_eq, map_smul, hψA1, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hψA_ne : ψ_A ≠ ω := fun heq ↦ by
    have h := congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ (f P).re) heq
    linarith
  have hdim_ω_pos : 0 < B.spectralDim T P ω := B.spectralDim_pos hT_norm hωP_pos hωP_lt
  have hdim_lt : B.spectralDim T P ω < B.spectralDim T P ψ_A :=
    B.spectralDim_strictMono_of_weight_lt hT_norm hT_eq hω1 hψA1 hωP_pos hψA_p_gt hψA_p_lt_q
  have hβ_pos : 0 < B.modularBeta P ψ_A :=
    B.modularBeta_pos (lt_trans hωP_pos hψA_p_gt) hψA_p_lt_q
  have hβ_lt : B.modularBeta P ψ_A < B.modularBeta P ω :=
    B.modularBeta_strictAnti_of_weight_lt hω1 hψA1 hωP_pos hψA_p_gt hψA_p_lt_q
  exact ⟨ω, ψ_A, α, E, T, P, P_Ω, R_D, R_A, ω.gnsStarAlgHom u, C u, A, M,
    hω1, hα_ns, hE1, hE_left, hω_fix, hT_norm, hT_eq, hT_nonscalar, hP, hP0, hP1,
    hωP_pos, hωP_lt, hωQ_lt,
    hRD_sa, hRD_inj, hRD_Ω, hRD_state, hRD_norm, hPΩ_i, hPΩ_s, hRD_PΩ,
    by change star (ω.gnsStarAlgHom u) = ω.gnsStarAlgHom u; rw [← map_star, hu_star],
    hU1, hU2, hC_id u, hpg1, hpg2,
    hA_sa, hM_L, hM_R, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hA_vac_neg, hRD_lt_RA,
    hgauge1, hgauge2, rfl, hψA1, hψA_ne, hψA_p_gt, hψA_p_lt_q, hψA_q_lt,
    hdim_ω_pos, hdim_lt, hβ_pos, hβ_lt⟩

/-- `B` admits a nontrivial projection `P` simultaneously carrying a free-energy minimizing state
`ω_fe`, a conservative Doob-Schur diffusion generator `L_d = P_d - 1` with positive diffusion metric
and nontrivial Doob deformation, and a GNS inner-fluctuation back-reaction triple. -/
theorem exists_doob_schur_inner_fluctuation_witness :
    ∃ (P : B.Alg) (ω_fe ω ψ_A : B.Alg →ₚ[ℂ] ℂ)
      (P_d L_d T : B.Alg →L[ℂ] B.Alg)
      (R_D R_A U C_u A : ω.GNS →L[ℂ] ω.GNS),
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      ω_fe 1 = 1 ∧
      0 < (ω_fe P).re ∧ (ω_fe P).re < (ω_fe (1 - P)).re ∧ (ω_fe (1 - P)).re < 1 ∧
      0 < B.modularBeta P ω_fe ∧
      (∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 →
        B.projectionFreeEnergy ω_fe P ω_fe ≤ B.projectionFreeEnergy ω_fe P φ ∧
        (B.projectionFreeEnergy ω_fe P φ = B.projectionFreeEnergy ω_fe P ω_fe ↔ φ P = ω_fe P)) ∧
      P_d 1 = 1 ∧ L_d = P_d - 1 ∧ L_d 1 = 0 ∧
      Ring.inverse (1 + P) * (1 + P) = 1 ∧ (1 + P) * Ring.inverse (1 + P) = 1 ∧
      doobGen L_d (1 + P) 1 = 0 ∧
      (doobNormSim P_d (1 + P) - 1) 1 = 0 ∧
      (0 : B.Alg) ≤ genCarreDuChamp L_d P ∧
      0 < (diffMetric ω L_d P).re ∧
      doobGen L_d (1 + P) ≠ L_d ∧
      doobNormSim P_d (1 + P) - 1 ≠ L_d ∧
      ω 1 = 1 ∧ 1 < (ω (T 1)).re ∧
      T ≠ (ω (T 1)) • (1 : B.Alg →L[ℂ] B.Alg) ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧
      B.resolventState ω R_D = ω ∧ ‖R_D‖ = 1 ∧
      IsSelfAdjoint A ∧ R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      (⟪gnsCyclicVector ω, A (gnsCyclicVector ω)⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A) =
        (U.comp R_A).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A)‖ = ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧ ψ_A 1 = 1 ∧ ψ_A ≠ ω ∧
      (ω P).re < (ψ_A P).re ∧ (ψ_A P).re < (ψ_A (1 - P)).re ∧
      0 < B.spectralDim T P ω ∧
      B.spectralDim T P ω < B.spectralDim T P ψ_A ∧
      B.modularBeta P ψ_A < B.modularBeta P ω := by
  rcases B.exists_full_gns_inner_fluctuation_backreaction_witness with
    ⟨ω, ψ_A, _, _, T, P, _, R_D, R_A, U, C_u, A, _,
      hω1, _, _, _, _, hT_norm, _, hT_ns, hP, hP0, hP1, hωP_pos, hωP_lt, hωQ_lt,
      hRD_sa, hRD_inj, _, hRD_st, hRD_n, _, _, _,
      _, _, _, _, _, _,
      hA_sa, _, _, hRA_eq, hRA_sa, hRA_inj, _, _, hAvac, hlt, hg1, hg2,
      hψ_eq, hψ1, hψne, hψp, hψpq, _, hdim0, hdim_lt, _, hβ_lt⟩
  rcases B.exists_projectionFreeEnergy_minimizer hP hP0 hP1 with
    ⟨ω_fe, hωfe1, hwP, hwPQ, hwQ, hβfe, hvar, _⟩
  let P_d : B.Alg →L[ℂ] B.Alg := (posMapCLM ω).smulRight (1 : B.Alg)
  let L_d : B.Alg →L[ℂ] B.Alg := P_d - 1
  have hPd1 : P_d 1 = 1 := by
    change ω 1 • (1 : B.Alg) = 1
    rw [hω1, one_smul]
  have hLd1 : L_d 1 = 0 := by
    change P_d 1 - 1 = 0
    rw [hPd1, sub_self]
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  let g_d : B.Alg := 1 - ((2 : ℂ)⁻¹) • P
  have hgL : g_d * (1 + P) = 1 := by
    dsimp only [g_d]
    rw [sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, hPsq, ← two_smul ℂ P,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    abel
  have hgR : (1 + P) * g_d = 1 := by
    dsimp only [g_d]
    rw [mul_sub, mul_one, mul_smul_comm, add_mul, one_mul, hPsq, ← two_smul ℂ P,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    abel
  have hinv_h : Ring.inverse (1 + P) = g_d := Ring.inverse_unit ⟨1 + P, g_d, hgR, hgL⟩
  have hωP_re : ω P = ((ω P).re : ℂ) := by
    have hnn : (0 : B.Alg) ≤ P := by rw [← hP.1]; exact star_mul_self_nonneg P
    exact Complex.ext rfl (by simp [(Complex.le_def.mp (posMap_nonneg ω hnn)).2.symm])
  have hsum_re : (ω P).re + (ω (1 - P)).re = 1 := by
    have h : ω P + ω (1 - P) = 1 := by rw [← map_add, add_sub_cancel, hω1]
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re h
  have hωP_lt1 : (ω P).re < 1 := by linarith
  have hP_d_h : P_d (1 + P) = (1 + ω P) • (1 : B.Alg) := by
    change ω (1 + P) • (1 : B.Alg) = (1 + ω P) • (1 : B.Alg)
    rw [map_add, hω1]
  have h1pωP_ne : (1 : ℂ) + ω P ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hinv_Pdh : Ring.inverse (P_d (1 + P)) = ((1 + ω P)⁻¹) • (1 : B.Alg) := by
    rw [hP_d_h]
    apply Ring.inverse_unit
      ⟨(1 + ω P) • (1 : B.Alg), ((1 + ω P)⁻¹) • (1 : B.Alg), ?_, ?_⟩
    · rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ h1pωP_ne, one_smul]
    · rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ h1pωP_ne, one_smul]
  have hdoobNorm1 : (doobNormSim P_d (1 + P) - 1) 1 = 0 := by
    change Ring.inverse (P_d (1 + P)) * P_d ((1 + P) * 1) - 1 = 0
    rw [mul_one, hinv_Pdh, hP_d_h, smul_mul_smul_comm, mul_one,
      inv_mul_cancel₀ h1pωP_ne, one_smul, sub_self]
  have hcdc_eq : genCarreDuChamp L_d P =
      ((ω P).re : ℂ) • (1 - P) + ((1 - (ω P).re : ℝ) : ℂ) • P := by
    unfold genCarreDuChamp
    rw [hP.1, hP.2.star_eq]
    change (ω P • (1 : B.Alg) - P) - P * (ω P • (1 : B.Alg) - P) -
      (ω P • (1 : B.Alg) - P) * P = _
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hPsq,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, smul_sub, one_smul]
    nth_rw 1 [hωP_re]
    nth_rw 2 [hωP_re]
    nth_rw 3 [hωP_re]
    abel
  have hcdc_nn : (0 : B.Alg) ≤ genCarreDuChamp L_d P := by
    rw [hcdc_eq]
    have hscale : ∀ (r : ℝ) {x : B.Alg}, 0 ≤ r → (0 : B.Alg) ≤ x →
        (0 : B.Alg) ≤ (r : ℂ) • x := fun r x hr hx ↦ by
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hx
      rcases hx with ⟨y, rfl⟩
      have heq : (r : ℂ) • (star y * y) =
          star (((Real.sqrt r : ℝ) : ℂ) • y) * (((Real.sqrt r : ℝ) : ℂ) • y) := by
        rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
      rw [heq]; exact star_mul_self_nonneg _
    have hP_nn : (0 : B.Alg) ≤ P := by rw [← hP.1]; exact star_mul_self_nonneg P
    have hQ_nn : (0 : B.Alg) ≤ 1 - P := by
      rw [← hP.complement.1]; exact star_mul_self_nonneg (1 - P)
    exact add_nonneg (hscale _ hωP_pos.le hQ_nn) (hscale _ (by linarith) hP_nn)
  have hmetric_pos : 0 < (diffMetric ω L_d P).re := by
    unfold diffMetric
    rw [hcdc_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero]
    have h1 : 0 < (ω P).re * (ω (1 - P)).re := mul_pos hωP_pos (lt_trans hωP_pos hωP_lt)
    have h2 : 0 < (1 - (ω P).re) * (ω P).re := mul_pos (by linarith) hωP_pos
    linarith
  have hPd_hP : P_d ((1 + P) * P) = ((2 : ℂ) * ω P) • (1 : B.Alg) := by
    have hmul : (1 + P) * P = (2 : ℂ) • P := by rw [add_mul, one_mul, hPsq, two_smul]
    rw [hmul]
    change ω ((2 : ℂ) • P) • (1 : B.Alg) = ((2 : ℂ) * ω P) • (1 : B.Alg)
    rw [map_smul, smul_eq_mul]
  have hdoobGen_ne : doobGen L_d (1 + P) ≠ L_d := by
    intro heq
    have hPev := congrArg (fun M : B.Alg →L[ℂ] B.Alg ↦ M P) heq
    change Ring.inverse (1 + P) * L_d ((1 + P) * P) -
        Ring.inverse (1 + P) * L_d (1 + P) * P = L_d P at hPev
    have h1 : (1 + P) * (Ring.inverse (1 + P) * L_d ((1 + P) * P) -
        Ring.inverse (1 + P) * L_d (1 + P) * P) = (1 + P) * L_d P :=
      congrArg ((1 + P) * ·) hPev
    have hcancel : (1 + P) * (Ring.inverse (1 + P) * L_d ((1 + P) * P) -
        Ring.inverse (1 + P) * L_d (1 + P) * P) = L_d ((1 + P) * P) - L_d (1 + P) * P := by
      rw [hinv_h, mul_sub, ← mul_assoc (1 + P) g_d, ← mul_assoc (1 + P) (g_d * _),
        ← mul_assoc (1 + P) g_d, hgR, one_mul, one_mul]
    rw [hcancel] at h1
    have hL1 : L_d ((1 + P) * P) = ((2 : ℂ) * ω P) • (1 : B.Alg) - (2 : ℂ) • P := by
      change P_d ((1 + P) * P) - (1 + P) * P = _
      rw [hPd_hP, add_mul, one_mul, hPsq, two_smul]
    have hL2 : L_d (1 + P) * P = (1 + ω P) • P - (2 : ℂ) • P := by
      change (P_d (1 + P) - (1 + P)) * P = _
      rw [hP_d_h, sub_mul, smul_mul_assoc, one_mul, add_mul, one_mul, hPsq, two_smul]
    have hL3 : (1 + P) * L_d P = ω P • (1 : B.Alg) + ω P • P - (2 : ℂ) • P := by
      change (1 + P) * (ω P • (1 : B.Alg) - P) = _
      rw [mul_sub, add_mul, one_mul, mul_smul_comm, mul_one, add_mul, one_mul, hPsq, two_smul]
    rw [hL1, hL2, hL3] at h1
    have hmulQ := congrArg (· * (1 - P)) h1
    have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPsq, sub_self]
    simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, hPQ, smul_zero, sub_zero,
      add_zero] at hmulQ
    have hsub : ω P • (1 - P) = 0 := by
      have h2 := congrArg (· - ω P • (1 - P)) hmulQ
      rw [sub_self, mul_smul, two_smul, add_sub_cancel_right] at h2
      exact h2
    have hωP_ne : ω P ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
    exact hP1 (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hωP_ne)).symm
  have hdoobNorm_ne : doobNormSim P_d (1 + P) - 1 ≠ L_d := by
    intro heq
    have hPev := congrArg (fun M : B.Alg →L[ℂ] B.Alg ↦ M P) heq
    change Ring.inverse (P_d (1 + P)) * P_d ((1 + P) * P) - P = ω P • (1 : B.Alg) - P at hPev
    rw [hinv_Pdh, hPd_hP, smul_mul_smul_comm, mul_one] at hPev
    have hsc : ((1 + ω P)⁻¹ * ((2 : ℂ) * ω P)) • (1 : B.Alg) = ω P • (1 : B.Alg) :=
      sub_left_inj.mp hPev
    have hω_eq := congrArg (fun z : B.Alg ↦ ω z) hsc
    rw [map_smul, map_smul, hω1, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hω_eq
    have hmul := congrArg ((1 + ω P) * ·) hω_eq
    rw [← mul_assoc, mul_inv_cancel₀ h1pωP_ne, one_mul] at hmul
    have hre := congrArg Complex.re hmul
    rw [hωP_re] at hre
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.one_im, zero_mul, sub_zero,
      show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num] at hre
    nlinarith
  exact ⟨P, ω_fe, ω, ψ_A, P_d, L_d, T, R_D, R_A, U, C_u, A,
    hP, hP0, hP1, hωfe1, hwP, hwPQ, hwQ, hβfe, hvar,
    hPd1, rfl, hLd1, by rw [hinv_h]; exact hgL, by rw [hinv_h]; exact hgR,
    doobGen_one L_d (1 + P), hdoobNorm1, hcdc_nn, hmetric_pos, hdoobGen_ne, hdoobNorm_ne,
    hω1, hT_norm, hT_ns, hRD_sa, hRD_inj, hRD_st, hRD_n,
    hA_sa, hRA_eq, hRA_sa, hRA_inj, hAvac, hlt, hg1, hg2,
    hψ_eq, hψ1, hψne, hψp, hψpq, hdim0, hdim_lt, hβ_lt⟩

end InnerFluctuationsAndBackReaction

end BoundedSystem
