module

public import BoundedSystem.System

/-!
This module defines the directed propagator `dirPropagator f = Ring.inverse (1 - f)`, its
star-reflected causal counterparts (`starCausalPropagator`, `starHermitianCausalOp`), and its
automorphism-reflected backward, symmetric, causal, and hermitian causal counterparts for any
`BoundedSystem`:

- Dyson equations (`dirPropagator_dyson_left`, `dirPropagator_dyson_right`) and the operator
  resolvent identity (`dirPropagator_resolvent_diff`) for `dirPropagator (S f)` and
  `dirPropagator (T f)`.
- Nilpotent directed steps (`IsNilpotentStep f`) and the identity
  `starHermitianCausalOp f = fluxGenOf f`.
- Star and involutive automorphism symmetry laws for `bwdPropagator`, `symPropagator`,
  `causalPropagator`, `hermitianCausalOp`, `starCausalPropagator`, and `starHermitianCausalOp`.
-/

@[expose] public section

universe u

variable {B : BoundedSystem.{u}}

/-- Directed algebraic propagator `Ring.inverse (1 - f)`. -/
noncomputable def dirPropagator (f : B.Alg) : B.Alg :=
  Ring.inverse (1 - f)

/-- Zero coupling gives the identity propagator. -/
theorem dirPropagator_zero : dirPropagator (0 : B.Alg) = 1 := by
  simp [dirPropagator]

/-- Left Dyson equation `G = 1 + G * f` characterizes left invertibility `G * (1 - f) = 1`. -/
theorem dirPropagator_dyson_left (f : B.Alg) :
    dirPropagator f * (1 - f) = 1 ↔ dirPropagator f = 1 + dirPropagator f * f := by
  constructor
  · intro hL
    have h1 : dirPropagator f - dirPropagator f * f = 1 := by
      simpa [mul_sub, mul_one] using hL
    exact eq_add_of_sub_eq h1
  · intro h
    have h1 : dirPropagator f - dirPropagator f * f = 1 := sub_eq_of_eq_add h
    simpa [mul_sub, mul_one] using h1

/-- Right Dyson equation `G = 1 + f * G` characterizes right invertibility `(1 - f) * G = 1`. -/
theorem dirPropagator_dyson_right (f : B.Alg) :
    (1 - f) * dirPropagator f = 1 ↔ dirPropagator f = 1 + f * dirPropagator f := by
  constructor
  · intro hR
    have h1 : dirPropagator f - f * dirPropagator f = 1 := by
      simpa [sub_mul, one_mul] using hR
    exact eq_add_of_sub_eq h1
  · intro h
    have h1 : dirPropagator f - f * dirPropagator f = 1 := sub_eq_of_eq_add h
    simpa [sub_mul, one_mul] using h1

/-- An operator `S` is a left resolvent operator when `dirPropagator (S a) * (1 - S a) = 1` for
all `a`. -/
def IsLeftResolventOp (S : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, dirPropagator (S a) * (1 - S a) = 1

/-- An operator `T` is a right resolvent operator when `(1 - T a) * dirPropagator (T a) = 1` for
all `a`. -/
def IsRightResolventOp (T : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, (1 - T a) * dirPropagator (T a) = 1

/-- Resolvent identity for the directed propagator across any resolvent operators `S, T`. -/
theorem dirPropagator_resolvent_diff {S T : B.Alg →L[ℂ] B.Alg}
    (hSL : IsLeftResolventOp S) (hTR : IsRightResolventOp T) (f : B.Alg) :
    dirPropagator (S f) - dirPropagator (T f) =
      dirPropagator (S f) * (S f - T f) * dirPropagator (T f) := by
  have hdiff : (1 - T f) - (1 - S f) = S f - T f := by abel
  calc dirPropagator (S f) - dirPropagator (T f)
      = dirPropagator (S f) * ((1 - T f) * dirPropagator (T f)) -
          (dirPropagator (S f) * (1 - S f)) * dirPropagator (T f) := by
            rw [hTR f, hSL f, mul_one, one_mul]
    _ = dirPropagator (S f) * ((1 - T f) - (1 - S f)) * dirPropagator (T f) := by
            noncomm_ring
    _ = dirPropagator (S f) * (S f - T f) * dirPropagator (T f) := by
            rw [hdiff]

/-- Contractive resolvent identity for arbitrary bounded operators `S, T` with `‖S‖ < 1` and
`‖T‖ < 1` on any unit-ball element (`‖leftMulCLM f‖ ≤ 1`). -/
theorem dirPropagator_resolvent_diff_of_norm_lt {S T : B.Alg →L[ℂ] B.Alg}
    (hS : ‖S‖ < 1) (hT : ‖T‖ < 1) (f : B.Alg) (hf : ‖leftMulCLM f‖ ≤ 1) :
    dirPropagator (S f) - dirPropagator (T f) =
      dirPropagator (S f) * (S f - T f) * dirPropagator (T f) := by
  have hf1 : ‖f‖ ≤ 1 := by
    have h2 : ‖f‖ ≤ ‖leftMulCLM f‖ := by
      simpa only [leftMulCLM, ContinuousLinearMap.mul_apply', mul_one, norm_one] using
        (leftMulCLM f).le_opNorm 1
    exact h2.trans hf
  have hSf : ‖S f‖ < 1 :=
    lt_of_le_of_lt (S.le_opNorm f) (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg S) hf1) hS)
  have hTf : ‖T f‖ < 1 :=
    lt_of_le_of_lt (T.le_opNorm f) (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg T) hf1) hT)
  have hSL : dirPropagator (S f) * (1 - S f) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one hSf)
  have hTR : (1 - T f) * dirPropagator (T f) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one hTf)
  have hdiff : (1 - T f) - (1 - S f) = S f - T f := by abel
  calc dirPropagator (S f) - dirPropagator (T f)
      = dirPropagator (S f) * ((1 - T f) * dirPropagator (T f)) -
          (dirPropagator (S f) * (1 - S f)) * dirPropagator (T f) := by
            rw [hTR, hSL, mul_one, one_mul]
    _ = dirPropagator (S f) * ((1 - T f) - (1 - S f)) * dirPropagator (T f) := by
            noncomm_ring
    _ = dirPropagator (S f) * (S f - T f) * dirPropagator (T f) := by
            rw [hdiff]

/-- An element is a nilpotent step if `(1 - f) * dirPropagator f = 1` and `dirPropagator f = 1 + f`
(which implies `f * f = 0`). -/
def IsNilpotentStep (f : B.Alg) : Prop :=
  (1 - f) * dirPropagator f = 1 ∧ dirPropagator f = 1 + f

/-- Backward propagator `Φ (dirPropagator f)` under a `*-automorphism` `Φ`. -/
noncomputable def bwdPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) : B.Alg :=
  Φ (dirPropagator f)

/-- Symmetric propagator `dirPropagator f + bwdPropagator Φ f`. -/
noncomputable def symPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) : B.Alg :=
  dirPropagator f + bwdPropagator Φ f

/-- Antisymmetric causal propagator `dirPropagator f - bwdPropagator Φ f`. -/
noncomputable def causalPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) : B.Alg :=
  dirPropagator f - bwdPropagator Φ f

/-- Hermitian causal operator `i • causalPropagator Φ f`. -/
noncomputable def hermitianCausalOp (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) : B.Alg :=
  Complex.I • causalPropagator Φ f

/-- Star-reflected causal propagator `dirPropagator f - star (dirPropagator f)`. -/
noncomputable def starCausalPropagator (f : B.Alg) : B.Alg :=
  dirPropagator f - star (dirPropagator f)

/-- Self-adjoint causal operator `i • starCausalPropagator f`. -/
noncomputable def starHermitianCausalOp (f : B.Alg) : B.Alg :=
  Complex.I • starCausalPropagator f

/-- `bwdPropagator Φ f = dirPropagator (Φ f)`. -/
theorem bwdPropagator_eq_dirPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) :
    bwdPropagator Φ f = dirPropagator (Φ f) := by
  unfold bwdPropagator dirPropagator
  by_cases hu : IsUnit (1 - f)
  · rcases hu with ⟨u, hu⟩
    have h1 : Φ u * Φ ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have h2 : Φ ↑u⁻¹ * Φ u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    let v : B.Algˣ := ⟨Φ u, Φ ↑u⁻¹, h1, h2⟩
    have hv : (v : B.Alg) = 1 - Φ f := by
      change Φ u = 1 - Φ f
      rw [hu, map_sub, map_one]
    rw [← hu, Ring.inverse_unit u, ← hv, Ring.inverse_unit v]; rfl
  · have hnu : ¬ IsUnit (1 - Φ f) := by
      intro h
      apply hu
      rcases h with ⟨v, hv⟩
      have h1 : Φ.symm v * Φ.symm ↑v⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      have h2 : Φ.symm ↑v⁻¹ * Φ.symm v = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      refine ⟨⟨Φ.symm v, Φ.symm ↑v⁻¹, h1, h2⟩, ?_⟩
      change Φ.symm v = 1 - f
      rw [hv, map_sub, map_one, Φ.symm_apply_apply]
    rw [Ring.inverse_non_unit _ hu, map_zero, Ring.inverse_non_unit _ hnu]

/-- `star (dirPropagator f) = dirPropagator (star f)`. -/
theorem star_dirPropagator (f : B.Alg) : star (dirPropagator f) = dirPropagator (star f) := by
  unfold dirPropagator
  by_cases hu : IsUnit (1 - f)
  · rcases hu with ⟨u, hu⟩
    have h1 : star (u : B.Alg) * star (↑u⁻¹ : B.Alg) = 1 := by
      rw [← star_mul, Units.inv_mul, star_one]
    have h2 : star (↑u⁻¹ : B.Alg) * star (u : B.Alg) = 1 := by
      rw [← star_mul, Units.mul_inv, star_one]
    let v : B.Algˣ := ⟨star (u : B.Alg), star (↑u⁻¹ : B.Alg), h1, h2⟩
    have hv : (v : B.Alg) = 1 - star f := by
      change star (u : B.Alg) = 1 - star f
      rw [hu, star_sub, star_one]
    rw [← hu, Ring.inverse_unit u, ← hv, Ring.inverse_unit v]; rfl
  · have hnu : ¬ IsUnit (1 - star f) := by
      intro h
      apply hu
      rcases h with ⟨v, hv⟩
      have h1 : star (v : B.Alg) * star (↑v⁻¹ : B.Alg) = 1 := by
        rw [← star_mul, Units.inv_mul, star_one]
      have h2 : star (↑v⁻¹ : B.Alg) * star (v : B.Alg) = 1 := by
        rw [← star_mul, Units.mul_inv, star_one]
      refine ⟨⟨star (v : B.Alg), star (↑v⁻¹ : B.Alg), h1, h2⟩, ?_⟩
      change star (v : B.Alg) = 1 - f
      rw [hv, star_sub, star_one, star_star]
    rw [Ring.inverse_non_unit _ hu, star_zero, Ring.inverse_non_unit _ hnu]

/-- `starHermitianCausalOp f` is always self-adjoint. -/
theorem isSelfAdjoint_starHermitianCausalOp (f : B.Alg) :
    IsSelfAdjoint (starHermitianCausalOp f) := by
  change star (Complex.I • (dirPropagator f - star (dirPropagator f))) =
    Complex.I • (dirPropagator f - star (dirPropagator f))
  rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
    neg_sub]

/-- On any nilpotent directed step `f`, `starHermitianCausalOp f` equals `fluxGenOf f`. -/
theorem starHermitianCausalOp_of_nilpotent {f : B.Alg} (hf : IsNilpotentStep f) :
    starHermitianCausalOp f = fluxGenOf f := by
  unfold starHermitianCausalOp starCausalPropagator fluxGenOf
  rw [hf.2, star_add, star_one]
  congr 1
  abel

/-- `symPropagator` is even under any involutive `*-automorphism`. -/
theorem aut_symPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ) (f : B.Alg) :
    Φ (symPropagator Φ f) = symPropagator Φ f := by
  have hΦ2 : ∀ x : B.Alg, Φ (Φ x) = x := fun x ↦ by
    have h := Φ.symm_apply_apply x; rwa [hinv] at h
  simp [symPropagator, bwdPropagator, hΦ2, add_comm]

/-- `causalPropagator` is odd under any involutive `*-automorphism`. -/
theorem aut_causalPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ) (f : B.Alg) :
    Φ (causalPropagator Φ f) = -causalPropagator Φ f := by
  have hΦ2 : ∀ x : B.Alg, Φ (Φ x) = x := fun x ↦ by
    have h := Φ.symm_apply_apply x; rwa [hinv] at h
  simp [causalPropagator, bwdPropagator, hΦ2, neg_sub]

/-- `hermitianCausalOp` is odd under any involutive `*-automorphism`. -/
theorem aut_hermitianCausalOp {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ) (f : B.Alg) :
    Φ (hermitianCausalOp Φ f) = -hermitianCausalOp Φ f := by
  simp [hermitianCausalOp, map_smul, aut_causalPropagator hinv]

/-- For any involutive `*-automorphism` `Φ` and any `f`, the `Φ`-star-symmetrized element
`f + Φ (star f)` satisfies `star (dirPropagator _) = bwdPropagator Φ _`. -/
theorem star_dirPropagator_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ)
    (f : B.Alg) :
    star (dirPropagator (f + Φ (star f))) = bwdPropagator Φ (f + Φ (star f)) := by
  have hΦ2 : ∀ x : B.Alg, Φ (Φ x) = x := fun x ↦ by
    have h := Φ.symm_apply_apply x; rwa [hinv] at h
  have hsym : Φ (f + Φ (star f)) = star (f + Φ (star f)) := by
    rw [map_add, hΦ2, star_add, map_star, star_star, add_comm]
  rw [star_dirPropagator, ← hsym, bwdPropagator_eq_dirPropagator]

/-- For any involutive `*-automorphism` `Φ` and any `f`, the `Φ`-star-symmetrized element
`f + Φ (star f)` satisfies `star (bwdPropagator Φ _) = dirPropagator _`. -/
theorem star_bwdPropagator_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ)
    (f : B.Alg) :
    star (bwdPropagator Φ (f + Φ (star f))) = dirPropagator (f + Φ (star f)) := by
  rw [← star_dirPropagator_of_aut_eq_star hinv f, star_star]

/-- For any involutive `*-automorphism` `Φ` and any `f`, `starCausalPropagator` agrees with
`causalPropagator Φ` on `f + Φ (star f)`. -/
theorem starCausalPropagator_eq_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ)
    (f : B.Alg) :
    starCausalPropagator (f + Φ (star f)) = causalPropagator Φ (f + Φ (star f)) := by
  unfold starCausalPropagator causalPropagator
  rw [star_dirPropagator_of_aut_eq_star hinv f]

/-- `symPropagator Φ (f + Φ (star f))` is self-adjoint for any involutive `Φ` and any `f`. -/
theorem isSelfAdjoint_symPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ) (f : B.Alg) :
    IsSelfAdjoint (symPropagator Φ (f + Φ (star f))) := by
  change star (dirPropagator (f + Φ (star f)) + bwdPropagator Φ (f + Φ (star f))) =
    dirPropagator (f + Φ (star f)) + bwdPropagator Φ (f + Φ (star f))
  rw [star_add, star_dirPropagator_of_aut_eq_star hinv f,
    star_bwdPropagator_of_aut_eq_star hinv f, add_comm]

/-- `hermitianCausalOp Φ (f + Φ (star f))` is self-adjoint for any involutive `Φ` and any `f`. -/
theorem isSelfAdjoint_hermitianCausalOp {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ) (f : B.Alg) :
    IsSelfAdjoint (hermitianCausalOp Φ (f + Φ (star f))) := by
  change star (Complex.I • (dirPropagator (f + Φ (star f)) - bwdPropagator Φ (f + Φ (star f)))) =
    Complex.I • (dirPropagator (f + Φ (star f)) - bwdPropagator Φ (f + Φ (star f)))
  rw [star_smul, star_sub, star_dirPropagator_of_aut_eq_star hinv f,
    star_bwdPropagator_of_aut_eq_star hinv f, Complex.star_def, Complex.conj_I, neg_smul,
    ← smul_neg, neg_sub]

/-- Every `BoundedSystem` has a nonzero nilpotent step `e : B.Alg` (`IsNilpotentStep e`) and a
nonzero globally resolvent operator `S : B.Alg →L[ℂ] B.Alg` (`IsLeftResolventOp S` and
`IsRightResolventOp S` on all of `B.Alg`). -/
theorem exists_nilpotent_resolvent :
    ∃ (S : B.Alg →L[ℂ] B.Alg) (e : B.Alg),
      S ≠ 0 ∧ e ≠ 0 ∧ IsNilpotentStep e ∧ IsLeftResolventOp S ∧ IsRightResolventOp S := by
  rcases B.exists_nilpotent_step_element with ⟨e, he_ne, hRe, hdir_e⟩
  have he_sq : e * e = 0 := by
    rw [hdir_e] at hRe
    have h1 : 1 - e * e = 1 := by
      calc 1 - e * e = (1 - e) * (1 + e) := by simp [sub_mul, mul_add]
        _ = 1 := hRe
    simpa using h1
  have hnilp_of_sq : ∀ x : B.Alg, x * x = 0 →
      (1 - x) * dirPropagator x = 1 ∧ dirPropagator x * (1 - x) = 1 ∧
        dirPropagator x = 1 + x := fun x hx ↦ by
    have hL : (1 + x) * (1 - x) = 1 := by simp [add_mul, mul_sub, hx]
    have hR : (1 - x) * (1 + x) = 1 := by simp [sub_mul, mul_add, hx]
    let u : B.Algˣ := ⟨1 - x, 1 + x, hR, hL⟩
    have hdir : dirPropagator x = 1 + x := by
      unfold dirPropagator
      exact Ring.inverse_unit u
    refine ⟨?_, ?_, hdir⟩
    · rw [hdir]; exact hR
    · rw [hdir]; exact hL
  obtain ⟨ω, _, hω_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hω1 : ω 1 = 1 := by simpa using hω_one
  let S : B.Alg →L[ℂ] B.Alg := ω.smulRight e
  have hS_ne : S ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) h0
    change ω 1 • e = 0 at h1
    rw [hω1, one_smul] at h1
    exact he_ne h1
  have hS_sq : ∀ a : B.Alg, S a * S a = 0 := fun a ↦ by
    change (ω a • e) * (ω a • e) = 0
    rw [smul_mul_smul_comm, he_sq, smul_zero]
  exact ⟨S, e, hS_ne, he_ne, ⟨hRe, hdir_e⟩, fun a ↦ (hnilp_of_sq (S a) (hS_sq a)).2.1,
    fun a ↦ (hnilp_of_sq (S a) (hS_sq a)).1⟩
