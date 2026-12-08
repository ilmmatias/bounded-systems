module

public import BoundedSystem.QuantumMechanics
public import BoundedSystem.InnerFluctuations

/-!
This module derives generator-level non-Abelian Yang-Mills gauge theory on a `BoundedSystem`:

- Operator curvature `fieldStrength D E = D ∘ E - E ∘ D` for bounded linear covariant derivative
  generators `D, E : B.Alg →L[ℂ] B.Alg`, proving antisymmetry, vanishing on commuting generators,
  and the Jacobi-Bianchi identity (`bianchi_identity`).
- Yang-Mills current `ymCurrent D E = fieldStrength D (fieldStrength D E)` and Yang-Mills action
  `ymAction ω D E x = gnsNormSq ω (fieldStrength D E x)` with nonnegativity, symmetry, and
  `*-endomorphism` covariance.
- `exists_yang_mills_euler_lagrange_and_bianchi` constructs internal Pauli covariant derivatives
  with nonzero curvature, positive Yang-Mills action, and non-vanishing Yang-Mills current.
- `exists_rg_running_ymAction_witness` exhibits downward RG running of `ymAction` under
  coarse-graining `rgPullback E`.
- `exists_full_gns_connes_ym_unification_witness` couples a full-GNS inner-fluctuation back-reaction
  to a localized Yang-Mills action shift `0 < ymAction ω < ymAction ψ_A`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

section GeneralYangMills

variable {B : BoundedSystem.{u}}

/-- Generator-level curvature `D ∘ E - E ∘ D` of two bounded linear covariant derivative generators
`D, E : B.Alg →L[ℂ] B.Alg`. -/
noncomputable def fieldStrength (D E : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  D.comp E - E.comp D

theorem fieldStrength_antisymm (D E : B.Alg →L[ℂ] B.Alg) :
    fieldStrength E D = -fieldStrength D E := by
  unfold fieldStrength; abel

theorem fieldStrength_self (D : B.Alg →L[ℂ] B.Alg) :
    fieldStrength D D = 0 := by
  unfold fieldStrength; exact sub_self _

theorem fieldStrength_eq_zero_iff (D E : B.Alg →L[ℂ] B.Alg) :
    fieldStrength D E = 0 ↔ D.comp E = E.comp D :=
  sub_eq_zero

/-- Bianchi identity `F(D, F(E, G)) + F(E, F(G, D)) + F(G, F(D, E)) = 0` for any three bounded
linear generators `D, E, G`. -/
theorem bianchi_identity (D E G : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    fieldStrength D (fieldStrength E G) x +
      fieldStrength E (fieldStrength G D) x +
      fieldStrength G (fieldStrength D E) x = 0 := by
  change (D (E (G x) - G (E x)) - (E (G (D x)) - G (E (D x)))) +
      (E (G (D x) - D (G x)) - (G (D (E x)) - D (G (E x)))) +
      (G (D (E x) - E (D x)) - (D (E (G x)) - E (D (G x)))) = 0
  simp only [map_sub]
  abel

/-- Yang-Mills current `fieldStrength D (fieldStrength D E)`. -/
noncomputable def ymCurrent (D E : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  fieldStrength D (fieldStrength D E)

/-- Yang-Mills action `gnsNormSq ω (fieldStrength D E x)` evaluated on a state `ω` and probe element
`x`. -/
noncomputable def ymAction (ω : B.Alg →ₚ[ℂ] ℂ) (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : ℝ :=
  gnsNormSq ω (fieldStrength D E x)

theorem ymAction_nonneg (ω : B.Alg →ₚ[ℂ] ℂ) (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    0 ≤ ymAction ω D E x :=
  gnsNormSq_nonneg ω _

theorem ymAction_symm (ω : B.Alg →ₚ[ℂ] ℂ) (D E : B.Alg →L[ℂ] B.Alg) (x : B.Alg) :
    ymAction ω E D x = ymAction ω D E x := by
  unfold ymAction
  rw [fieldStrength_antisymm]
  change gnsNormSq ω (-(fieldStrength D E x)) = gnsNormSq ω (fieldStrength D E x)
  unfold gnsNormSq
  rw [star_neg, neg_mul_neg]

theorem ymAction_eq_zero_of_commute (ω : B.Alg →ₚ[ℂ] ℂ) {D E : B.Alg →L[ℂ] B.Alg}
    (h : D.comp E = E.comp D) (x : B.Alg) :
    ymAction ω D E x = 0 := by
  unfold ymAction
  rw [(fieldStrength_eq_zero_iff D E).mpr h]
  change gnsNormSq ω 0 = 0
  unfold gnsNormSq; simp

/-- Covariance of `ymAction` under any `ω`-preserving `*-endomorphism` `Φ` intertwining the
generators. -/
theorem ymAction_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {D E D' E' : B.Alg →L[ℂ] B.Alg}
    (hinv : pullbackPosMap Φ ω = ω)
    (hD : D'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp D)
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E) (x : B.Alg) :
    ymAction ω D' E' (Φ x) = ymAction ω D E x := by
  have hD' : ∀ a : B.Alg, D' (Φ a) = Φ (D a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hD
  have hE' : ∀ a : B.Alg, E' (Φ a) = Φ (E a) := fun a ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T a) hE
  have hF : fieldStrength D' E' (Φ x) = Φ (fieldStrength D E x) := by
    change D' (E' (Φ x)) - E' (D' (Φ x)) = Φ (D (E x) - E (D x))
    rw [hE' x, hD' (E x), hD' x, hE' (D x), map_sub]
  unfold ymAction
  rw [hF, gnsNormSq_starAlgHom_of_invariant hinv]

end GeneralYangMills

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state `ω` and internal Pauli covariant derivative generators
`(adOp X, adOp Y, adOp Z)` satisfying the Bianchi identity with nonzero curvature, positive
Yang-Mills action, and non-vanishing Yang-Mills current. -/
theorem exists_yang_mills_euler_lagrange_and_bianchi :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (rotY rotZ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X : B.Alg),
      ω 1 = 1 ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint (rotY X) ∧ IsSelfAdjoint (rotZ X) ∧
      fieldStrength (adOp X) (adOp (rotY X)) ≠ 0 ∧
      0 < ymAction ω (adOp X) (adOp (rotY X)) X ∧
      ymCurrent (adOp X) (adOp (rotY X)) ≠ 0 ∧
      fieldStrength (adOp X) (fieldStrength (adOp (rotY X)) (adOp (rotZ X))) +
        fieldStrength (adOp (rotY X)) (fieldStrength (adOp (rotZ X)) (adOp X)) +
        fieldStrength (adOp (rotZ X)) (fieldStrength (adOp X) (adOp (rotY X))) = 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, _, _, rotY, rotZ, X, hω1, _, _, _, _, _, hX, hY, hZ, hXsq, hYsq, hZsq,
      hXY, hZX, _, _, _, _, _, _, _, _, _, _, _⟩
  set Y : B.Alg := rotY X
  set Z : B.Alg := rotZ X
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hX.star_eq, hY.star_eq, star_smul, hZ.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ.star_eq, hX.star_eq, star_smul, hY.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hXsq' : X * X = 1 := by rwa [hX.star_eq] at hXsq
  have hYsq' : Y * Y = 1 := by rwa [hY.star_eq] at hYsq
  have hZsq' : Z * Z = 1 := by rwa [hZ.star_eq] at hZsq
  have hFX : fieldStrength (adOp X) (adOp Y) X = (-4 : ℂ) • Y := by
    change X * (Y * X - X * Y) - (Y * X - X * Y) * X -
      (Y * (X * X - X * X) - (X * X - X * X) * Y) = (-4 : ℂ) • Y
    rw [sub_self, mul_zero, zero_mul, sub_self, sub_zero, hYX, hXY, neg_smul, sub_neg_eq_add,
      ← two_smul ℂ, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, hXZ, hZX, neg_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul,
      smul_smul]
    congr 1
    calc (2 : ℂ) * Complex.I * 2 * Complex.I = 4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by rw [Complex.I_mul_I]; ring
  have hact : ymAction ω (adOp X) (adOp Y) X = 16 := by
    unfold ymAction gnsNormSq
    rw [hFX, star_smul, smul_mul_smul_comm, hYsq, map_smul, hω1, smul_eq_mul, mul_one]
    have h16 : star (-4 : ℂ) * (-4 : ℂ) = ((16 : ℝ) : ℂ) := by simp; norm_num
    rw [h16, Complex.ofReal_re]
  have hF_ne : fieldStrength (adOp X) (adOp Y) ≠ 0 := fun h0 ↦ by
    have hact0 : ymAction ω (adOp X) (adOp Y) X = 0 := by
      unfold ymAction; rw [h0]; change gnsNormSq ω 0 = 0; unfold gnsNormSq; simp
    rw [hact] at hact0; norm_num at hact0
  have hcurX : ymCurrent (adOp X) (adOp Y) X = ((8 : ℂ) * Complex.I) • Z := by
    change adOp X (fieldStrength (adOp X) (adOp Y) X) -
      fieldStrength (adOp X) (adOp Y) (adOp X X) = ((8 : ℂ) * Complex.I) • Z
    have hXX : adOp X X = 0 := by change X * X - X * X = 0; exact sub_self _
    rw [hFX, hXX, map_zero, sub_zero]
    change X * ((-4 : ℂ) • Y) - ((-4 : ℂ) • Y) * X = _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hXY, hYX, ← sub_smul, smul_smul]
    congr 1; ring
  have hcur_ne : ymCurrent (adOp X) (adOp Y) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T X) h0
    change ymCurrent (adOp X) (adOp Y) X = 0 at h1
    rw [hcurX] at h1
    have hZ0 : Z = 0 :=
      (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    rw [hZ0, mul_zero] at hZsq'
    exact one_ne_zero hZsq'.symm
  exact ⟨ω, rotY, rotZ, X, hω1, hX, hY, hZ, hF_ne, by rw [hact]; norm_num, hcur_ne,
    by ext x; exact bianchi_identity (adOp X) (adOp Y) (adOp Z) x⟩

/-- Full-GNS Connes-Yang-Mills unification witness coupling an asymmetric free-energy state `ω`, its
GNS inner fluctuation `A` (`1 = ‖R_D‖ < ‖R_A‖`, unitary gauge covariance), and its resolvent-dressed
back-reaction `ψ_A = resolventState ω R_A` to a localized Yang-Mills action shift
`0 < ymAction ω (adOp X) (adOp Y) X < ymAction ψ_A (adOp X) (adOp Y) X`. -/
theorem exists_full_gns_connes_ym_unification_witness :
    ∃ (X : B.Alg) (rotY : B.Alg ≃⋆ₐ[ℂ] B.Alg) (ω ψ_A : B.Alg →ₚ[ℂ] ℂ)
      (R_D R_A U C_u A M : ω.GNS →L[ℂ] ω.GNS),
      IsProjection (star X * X) ∧
      star X * X ≠ 0 ∧ star X * X ≠ 1 ∧
      ω 1 = 1 ∧ ψ_A 1 = 1 ∧ ψ_A ≠ ω ∧
      IsSelfAdjoint R_D ∧ Function.Injective R_D ∧ ‖R_D‖ = 1 ∧
      IsSelfAdjoint U ∧
      (star U).comp U = 1 ∧ U.comp (star U) = 1 ∧
      (R_D.comp C_u).comp R_D = -(R_D.comp U - U.comp R_D) ∧
      B.connesFluctResolvent ω R_D (U.comp C_u) = (U.comp R_D).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (U.comp C_u)‖ = ‖R_D‖ ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint (rotY X) ∧
      star (rotY X) * rotY X = star X * X ∧
      fieldStrength (adOp X) (adOp (rotY X)) ≠ 0 ∧
      IsSelfAdjoint A ∧ M.comp (1 + A.comp R_D) = 1 ∧ (1 + A.comp R_D).comp M = 1 ∧
      R_A = B.connesFluctResolvent ω R_D A ∧
      IsSelfAdjoint R_A ∧ Function.Injective R_A ∧
      R_A - R_D = -((R_D.comp A).comp R_A) ∧
      R_A - R_D = -((R_A.comp A).comp R_D) ∧
      (⟪gnsCyclicVector ω, A (gnsCyclicVector ω)⟫_ℂ).re < 0 ∧
      ‖R_D‖ < ‖R_A‖ ∧
      B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A) =
        (U.comp R_A).comp (star U) ∧
      ‖B.connesFluctResolvent ω R_D (B.connesGaugeTransform ω U C_u A)‖ = ‖R_A‖ ∧
      ψ_A = B.resolventState ω R_A ∧
      0 < ymAction ω (adOp X) (adOp (rotY X)) X ∧
      ymAction ω (adOp X) (adOp (rotY X)) X <
        ymAction ψ_A (adOp X) (adOp (rotY X)) X := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, _⟩
  have h12 : star s₁ * s₂ = 0 := by
    have hP1 : s₁ * star s₁ * (s₁ * star s₁) = s₁ * star s₁ := by
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [h1, mul_one]
    have hprod : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
      have h := congrArg (fun u ↦ (s₁ * star s₁) * u) hsum
      rw [mul_add, mul_one, hP1] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h1, h2, one_mul, mul_one]
      _ = star s₁ * ((s₁ * star s₁) * (s₂ * star s₂)) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul, star_star] using h
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  have hP : IsProjection P :=
    ⟨by dsimp only [P]; rw [star_mul, star_star]
        calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hQeq : 1 - P = Q := by dsimp only [P, Q]; exact (eq_sub_of_add_eq' hsum).symm
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun x ↦ star s₁ * x * s₁) h0
    have hl : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    simp only [P, mul_zero, zero_mul] at h; rw [hl] at h; exact one_ne_zero h
  have hP1 : P ≠ 1 := fun h1' ↦ by
    have hQ0 : Q = 0 := by rw [← hQeq, h1', sub_self]
    have h := congrArg (fun x ↦ star s₂ * x * s₂) hQ0
    have hl : star s₂ * (s₂ * star s₂) * s₂ = 1 := by
      calc star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one]
    simp only [Q, mul_zero, zero_mul] at h; rw [hl] at h; exact one_ne_zero h
  rcases B.exists_projectionFreeEnergy_minimizer hP hP0 hP1 with
    ⟨ω, hω1, hwP_pos, hwP_lt, _, _, _, _⟩
  let u : B.Alg := P - (1 - P)
  have hu_star : star u = u := by
    dsimp only [u]; rw [star_sub, star_sub, star_one, hP.2.star_eq]
  have hu_sq : star u * u = 1 := by
    rw [hu_star]; dsimp only [u]
    have hPP : P * P = P := by simpa only [hP.2.star_eq] using hP.1
    have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
    have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, hQP, sub_zero]
    rw [sub_mul, mul_sub P, mul_sub (1 - P), hPP, hPQ, hQP, hQQ]; abel
  rcases exists_gns_spectral_gap_inner_fluctuation (ω := ω) (P := P) (u := u)
      hω1 hP.1 hP.2 hwP_pos hwP_lt hu_star hu_sq with
    ⟨_, R_D, R_A, A, M, C, _, _, _, hRD_sa, hRD_inj, _, hRD_norm, _,
      hC_id, hU1, hU2, hpg1, hpg2, hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj,
      hres_r, hres_l, hAvac, hRD_lt_RA, hgauge1, hgauge2,
      hψA1, hψA_p_gt, _, _⟩
  let ψ_A : B.Alg →ₚ[ℂ] ℂ := B.resolventState ω R_A
  change ψ_A 1 = 1 at hψA1
  change (ω P).re < (ψ_A P).re at hψA_p_gt
  have hψA_ne : ψ_A ≠ ω := fun heq ↦ by
    have h := congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ (f P).re) heq; linarith
  let w₁ : B.Alg := s₁ * s₁
  let w₂ : B.Alg := s₁ * s₂
  have hw1 : star w₁ * w₁ = 1 := by
    calc star (s₁ * s₁) * (s₁ * s₁) = star s₁ * (star s₁ * s₁) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h1, mul_one, h1]
  have hw2 : star w₂ * w₂ = 1 := by
    calc star (s₁ * s₂) * (s₁ * s₂) = star s₂ * (star s₁ * s₁) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h1, mul_one, h2]
  have hw12 : star w₁ * w₂ = 0 := by
    calc star (s₁ * s₁) * (s₁ * s₂) = star s₁ * (star s₁ * s₁) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h1, mul_one, h12]
  have hw21 : star w₂ * w₁ = 0 := by have h := congrArg star hw12; simpa [star_mul] using h
  let Q₁ : B.Alg := w₁ * star w₁
  let Q₂ : B.Alg := w₂ * star w₂
  let e : B.Alg := w₁ * star w₂
  have hQsum : Q₁ + Q₂ = P := by
    dsimp only [Q₁, Q₂, w₁, w₂, P]; rw [star_mul s₁ s₁, star_mul s₁ s₂]
    calc s₁ * s₁ * (star s₁ * star s₁) + s₁ * s₂ * (star s₂ * star s₁)
        = s₁ * (s₁ * star s₁ + s₂ * star s₂) * star s₁ := by noncomm_ring
      _ = s₁ * star s₁ := by rw [hsum, mul_one]
  have he_sq : e * e = 0 := by
    calc w₁ * star w₂ * (w₁ * star w₂) = w₁ * (star w₂ * w₁) * star w₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hw21, mul_zero, zero_mul]
  have hse_sq : star e * star e = 0 := by have h := congrArg star he_sq; simpa [star_mul] using h
  have he_se : e * star e = Q₁ := by
    dsimp only [e, Q₁]; rw [star_mul w₁ (star w₂), star_star]
    calc w₁ * star w₂ * (w₂ * star w₁) = w₁ * (star w₂ * w₂) * star w₁ := by simp only [mul_assoc]
      _ = w₁ * star w₁ := by rw [hw2, mul_one]
  have hse_e : star e * e = Q₂ := by
    dsimp only [e, Q₂]; rw [star_mul, star_star]
    calc w₂ * star w₁ * (w₁ * star w₂) = w₂ * (star w₁ * w₁) * star w₂ := by simp only [mul_assoc]
      _ = w₂ * star w₂ := by rw [hw1, mul_one]
  let X : B.Alg := e + star e
  let Y : B.Alg := Complex.I • (e - star e)
  let Z : B.Alg := Q₁ - Q₂
  have hX_sa : IsSelfAdjoint X := isSelfAdjoint_symGenOf e
  have hY_sa : IsSelfAdjoint Y := isSelfAdjoint_fluxGenOf e
  have hZ_sa : IsSelfAdjoint Z := by
    change star (Q₁ - Q₂) = Q₁ - Q₂
    dsimp only [Q₁, Q₂]
    rw [star_sub, star_mul w₁ (star w₁), star_mul w₂ (star w₂), star_star, star_star]
  have hPe : P * e = e := by
    dsimp only [P, e, w₁]
    calc s₁ * star s₁ * (s₁ * s₁ * star w₂) = s₁ * (star s₁ * s₁) * s₁ * star w₂ := by
          simp only [mul_assoc]
      _ = s₁ * s₁ * star w₂ := by rw [h1, mul_one]
  have hPse : P * star e = star e := by
    dsimp only [P, e]; rw [star_mul w₁ (star w₂), star_star]; dsimp only [w₂]
    calc s₁ * star s₁ * (s₁ * s₂ * star w₁) = s₁ * (star s₁ * s₁) * s₂ * star w₁ := by
          simp only [mul_assoc]
      _ = s₁ * s₂ * star w₁ := by rw [h1, mul_one]
  have hPX : P * X = X := by dsimp only [X]; rw [mul_add, hPe, hPse]
  have hPY : P * Y = Y := by dsimp only [Y]; rw [mul_smul_comm, mul_sub, hPe, hPse]
  have hXY : X * Y = (-Complex.I) • Z := by
    dsimp only [X, Y, Z]
    rw [mul_smul_comm, add_mul, mul_sub, mul_sub, he_sq, he_se, hse_e, hse_sq, zero_sub, sub_zero,
      neg_smul, ← smul_neg, neg_sub]
    congr 1; abel
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hY_sa.star_eq, hX_sa.star_eq, star_smul, hZ_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hQ1e : Q₁ * e = e := by
    dsimp only [Q₁, e]
    calc w₁ * star w₁ * (w₁ * star w₂) = w₁ * (star w₁ * w₁) * star w₂ := by simp only [mul_assoc]
      _ = e := by rw [hw1, mul_one]
  have hQ2e : Q₂ * e = 0 := by
    dsimp only [Q₂, e]
    calc w₂ * star w₂ * (w₁ * star w₂) = w₂ * (star w₂ * w₁) * star w₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hw21, mul_zero, zero_mul]
  have hQ1se : Q₁ * star e = 0 := by
    dsimp only [Q₁, e]; rw [star_mul w₁ (star w₂), star_star]
    calc w₁ * star w₁ * (w₂ * star w₁) = w₁ * (star w₁ * w₂) * star w₁ := by simp only [mul_assoc]
      _ = 0 := by rw [hw12, mul_zero, zero_mul]
  have hQ2se : Q₂ * star e = star e := by
    dsimp only [Q₂, e]; rw [star_mul w₁ (star w₂), star_star]
    calc w₂ * star w₂ * (w₂ * star w₁) = w₂ * (star w₂ * w₂) * star w₁ := by simp only [mul_assoc]
      _ = w₂ * star w₁ := by rw [hw2, mul_one]
  have hZX : Z * X = (-Complex.I) • Y := by
    dsimp only [Z, X, Y]
    rw [sub_mul, mul_add, mul_add, hQ1e, hQ1se, hQ2e, hQ2se, add_zero, zero_add, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hXZ : X * Z = Complex.I • Y := by
    have h := congrArg star hZX
    rw [star_mul, hZ_sa.star_eq, hX_sa.star_eq, star_smul, hY_sa.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg] at h
    exact h
  have hYsq : star Y * Y = P := by
    rw [hY_sa.star_eq]; dsimp only [Y]
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub,
      he_sq, he_se, hse_e, hse_sq, zero_sub, sub_zero]
    calc -(-Q₁ - Q₂) = Q₁ + Q₂ := by abel
      _ = P := hQsum
  have hFX : fieldStrength (adOp X) (adOp Y) X = (-4 : ℂ) • Y := by
    change X * (Y * X - X * Y) - (Y * X - X * Y) * X -
      (Y * (X * X - X * X) - (X * X - X * X) * Y) = (-4 : ℂ) • Y
    rw [sub_self, mul_zero, zero_mul, sub_self, sub_zero, hYX, hXY, neg_smul, sub_neg_eq_add,
      ← two_smul ℂ, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, hXZ, hZX, neg_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul,
      smul_smul]
    congr 1
    calc (2 : ℂ) * Complex.I * 2 * Complex.I = 4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by rw [Complex.I_mul_I]; ring
  have hym : ∀ φ : B.Alg →ₚ[ℂ] ℂ, ymAction φ (adOp X) (adOp Y) X = 16 * (φ P).re := fun φ ↦ by
    unfold ymAction gnsNormSq
    rw [hFX, star_smul, smul_mul_smul_comm, hYsq, map_smul, smul_eq_mul]
    have h16 : star (-4 : ℂ) * (-4 : ℂ) = ((16 : ℝ) : ℂ) := by simp; norm_num
    rw [h16, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hF_ne : fieldStrength (adOp X) (adOp Y) ≠ 0 := fun h0 ↦ by
    have hact0 : ymAction ω (adOp X) (adOp Y) X = 0 := by
      unfold ymAction; rw [h0]; change gnsNormSq ω 0 = 0; unfold gnsNormSq; simp
    rw [hym ω] at hact0; linarith
  have hXsq : star X * X = P := by
    rw [hX_sa.star_eq]; dsimp only [X]
    rw [add_mul, mul_add, mul_add, he_sq, hse_sq, he_se, hse_e, zero_add, add_zero, hQsum]
  let W : B.Alg := (1 - P) + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Y)
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) = 1 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h2; norm_num at h2
    field_simp [hne]; rw [sq]; exact h2.symm
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hXP : X * P = X := by
    have h := congrArg star hPX; rwa [star_mul, hP.2.star_eq, hX_sa.star_eq] at h
  have hYP : Y * P = Y := by
    have h := congrArg star hPY; rwa [star_mul, hP.2.star_eq, hY_sa.star_eq] at h
  have hQX : (1 - P) * X = 0 := by rw [sub_mul, one_mul, hPX, sub_self]
  have hQY : (1 - P) * Y = 0 := by rw [sub_mul, one_mul, hPY, sub_self]
  have hXQ : X * (1 - P) = 0 := by rw [mul_sub, mul_one, hXP, sub_self]
  have hYQ : Y * (1 - P) = 0 := by rw [mul_sub, mul_one, hYP, sub_self]
  have hXY_anti : X * Y + Y * X = 0 := by rw [hXY, hYX, neg_smul, neg_add_cancel]
  have hX2 : X * X = P := by rwa [hX_sa.star_eq] at hXsq
  have hY2 : Y * Y = P := by rwa [hY_sa.star_eq] at hYsq
  have hW_sa : star W = W := by
    dsimp only [W]
    rw [star_add, star_sub, star_one, hP.2.star_eq, star_smul, star_add, hX_sa.star_eq,
      hY_sa.star_eq, show star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ by simp]
  have hW_sq : W * W = 1 := by
    dsimp only [W]
    have hsum_sq : (X + Y) * (X + Y) = (2 : ℂ) • P := by
      rw [add_mul, mul_add X, mul_add Y, hX2, hY2, two_smul]
      calc P + X * Y + (Y * X + P) = (P + P) + (X * Y + Y * X) := by abel
        _ = P + P := by rw [hXY_anti, add_zero]
    have hQsq : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hPsq]; abel
    have h1 : (1 - P) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Y)) = 0 := by
      rw [mul_smul_comm, mul_add, hQX, hQY, add_zero, smul_zero]
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Y)) * (1 - P) = 0 := by
      rw [smul_mul_assoc, add_mul, hXQ, hYQ, add_zero, smul_zero]
    rw [add_mul, mul_add, mul_add, hQsq, h1, h2, add_zero, zero_add, smul_mul_smul_comm,
      hsum_sq, smul_smul, hsqrt2, one_smul]
    abel
  let rotY : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
    innerStarAlgEquiv (by rw [hW_sa]; exact hW_sq) (by rw [hW_sa]; exact hW_sq)
  have hrotY : rotY X = Y := by
    change W * X * star W = Y
    rw [hW_sa]; dsimp only [W]
    have hWX : ((1 - P) + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X + Y)) * X =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((X + Y) * X) := by
      rw [add_mul, hQX, zero_add, smul_mul_assoc]
    have hXQ' : ((X + Y) * X) * (1 - P) = 0 := by rw [mul_assoc, hXQ, mul_zero]
    rw [hWX, mul_add, smul_mul_assoc, hXQ', smul_zero, zero_add, smul_mul_smul_comm]
    have hYXY : Y * X * Y = -X := by
      rw [eq_neg_of_add_eq_zero_right hXY_anti, neg_mul, mul_assoc, hY2, hXP]
    have hmid : (X + Y) * X * (X + Y) = (2 : ℂ) • Y := by
      calc (X + Y) * X * (X + Y) = (P + Y * X) * (X + Y) := by rw [add_mul, hX2]
        _ = (P * X + P * Y) + (Y * X * X + Y * X * Y) := by
              rw [add_mul, mul_add P, mul_add (Y * X)]
        _ = (X + Y) + (Y + -X) := by rw [hPX, hPY, mul_assoc, hX2, hYP, hYXY]
        _ = (2 : ℂ) • Y := by rw [two_smul]; abel
    rw [hmid, smul_smul, hsqrt2, one_smul]
  refine ⟨X, rotY, ω, ψ_A, R_D, R_A, ω.gnsStarAlgHom u, C u, A, M,
    ?_, ?_, ?_, hω1, hψA1, hψA_ne, hRD_sa, hRD_inj, hRD_norm,
    by change star (ω.gnsStarAlgHom u) = ω.gnsStarAlgHom u; rw [← map_star, hu_star],
    hU1, hU2, hC_id u, hpg1, hpg2,
    hX_sa, ?_, ?_, ?_,
    hA_sa, hML, hMR, hRA_eq, hRA_sa, hRA_inj, hres_r, hres_l, hAvac, hRD_lt_RA,
    hgauge1, hgauge2, rfl, ?_, ?_⟩
  · rwa [hXsq]
  · rwa [hXsq]
  · rwa [hXsq]
  · rwa [hrotY]
  · rw [hrotY, hXsq]; exact hYsq
  · rwa [hrotY]
  · rw [hrotY, hym ω]; linarith
  · rw [hrotY, hym ω, hym ψ_A]; linarith

/-- `B` admits a coarse-graining map `E`, an `E`-fixed state `ω`, an off-fixed-point state `ψ`, and
localized covariant derivative generators whose Yang-Mills action runs downward under
`rgPullback E`. -/
theorem exists_rg_running_ymAction_witness :
    ∃ (E : B.Alg →ₚ[ℂ] B.Alg) (D G : B.Alg →L[ℂ] B.Alg) (x : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      ω 1 = 1 ∧ ψ 1 = 1 ∧ E 1 = 1 ∧
      B.rgPullback E ω = ω ∧
      B.rgPullback E ψ ≠ ψ ∧
      0 < ymAction ω D G x ∧
      ymAction (B.rgPullback E ψ) D G x = ymAction ω D G x ∧
      ymAction ω D G x < ymAction ψ D G x := by
  rcases B.exists_full_gns_connes_ym_unification_witness with
    ⟨X, rotY, ω, ψ_A, _, _, _, _, _, _,
      _, _, _, hω1, hψA1, hψA_ne, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hact_pos, hact_lt⟩
  set Y : B.Alg := rotY X
  let E : B.Alg →ₚ[ℂ] B.Alg :=
    { toLinearMap :=
        { toFun := fun a ↦ ω a • (1 : B.Alg)
          map_add' := fun a b ↦ by rw [map_add, add_smul]
          map_smul' := fun s a ↦ by simp only [RingHom.id_apply, map_smul, smul_eq_mul, smul_smul] }
      monotone' := fun a b hab ↦ by
        have hsub : (0 : B.Alg) ≤ b - a := sub_nonneg.mpr hab
        have hnn := Complex.le_def.mp (posMap_nonneg ω hsub)
        have hre : 0 ≤ (ω (b - a)).re := hnn.1
        have heq : ω (b - a) = ((ω (b - a)).re : ℂ) := by
          have him : (ω (b - a)).im = 0 := hnn.2.symm
          exact Complex.ext rfl (by simpa using him)
        let r : ℂ := (Real.sqrt (ω (b - a)).re : ℝ)
        have hrr : star r * r = ω (b - a) := by
          dsimp only [r]
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt hre, ← heq]
        have hsq : ω (b - a) • (1 : B.Alg) = star (r • (1 : B.Alg)) * (r • (1 : B.Alg)) := by
          rw [star_smul, smul_mul_smul_comm, star_one, mul_one, hrr]
        change ω a • (1 : B.Alg) ≤ ω b • (1 : B.Alg)
        exact sub_nonneg.mp (by rw [← sub_smul, ← map_sub, hsq]; exact star_mul_self_nonneg _) }
  have hE1 : E 1 = 1 := by change ω 1 • (1 : B.Alg) = 1; rw [hω1, one_smul]
  have hE_pull : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → B.rgPullback E φ = ω := fun φ hφ1 ↦ by
    ext a
    change φ (ω a • (1 : B.Alg)) = ω a
    rw [map_smul, hφ1, smul_eq_mul, mul_one]
  have hω_fix : B.rgPullback E ω = ω := hE_pull ω hω1
  have hψ_flow : B.rgPullback E ψ_A = ω := hE_pull ψ_A hψA1
  exact ⟨E, adOp X, adOp Y, X, ω, ψ_A, hω1, hψA1, hE1, hω_fix,
    by rw [hψ_flow]; exact hψA_ne.symm, hact_pos, by rw [hψ_flow], hact_lt⟩

end BoundedSystem
