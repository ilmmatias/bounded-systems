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

/-- Left Dyson equation `G = 1 + G * f` for `G = dirPropagator f`. -/
theorem dirPropagator_dyson_left {f : B.Alg}
    (hL : dirPropagator f * (1 - f) = 1) :
    dirPropagator f = 1 + dirPropagator f * f := by
  have h1 : dirPropagator f - dirPropagator f * f = 1 := by
    simpa [mul_sub, mul_one] using hL
  exact eq_add_of_sub_eq h1

/-- Right Dyson equation `G = 1 + f * G` for `G = dirPropagator f`. -/
theorem dirPropagator_dyson_right {f : B.Alg}
    (hR : (1 - f) * dirPropagator f = 1) :
    dirPropagator f = 1 + f * dirPropagator f := by
  have h1 : dirPropagator f - f * dirPropagator f = 1 := by
    simpa [sub_mul, one_mul] using hR
  exact eq_add_of_sub_eq h1

/-- Resolvent identity for the directed propagator. -/
theorem dirPropagator_resolvent_diff (S T : B.Alg →L[ℂ] B.Alg) {f : B.Alg}
    (hSL : dirPropagator (S f) * (1 - S f) = 1)
    (hTR : (1 - T f) * dirPropagator (T f) = 1) :
    dirPropagator (S f) - dirPropagator (T f) =
      dirPropagator (S f) * (S f - T f) * dirPropagator (T f) := by
  have hdiff : (1 - T f) - (1 - S f) = S f - T f := by abel
  calc dirPropagator (S f) - dirPropagator (T f)
      = dirPropagator (S f) * ((1 - T f) * dirPropagator (T f)) -
          (dirPropagator (S f) * (1 - S f)) * dirPropagator (T f) := by
            rw [hTR, hSL, mul_one, one_mul]
    _ = dirPropagator (S f) * ((1 - T f) - (1 - S f)) * dirPropagator (T f) := by
            noncomm_ring
    _ = dirPropagator (S f) * (S f - T f) * dirPropagator (T f) := by
            rw [hdiff]

/-- An element `f : B.Alg` is a nilpotent step if `(1 - f) * dirPropagator f = 1` and
`dirPropagator f = 1 + f` (which implies `f * f = 0`). -/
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

/-- `starHermitianCausalOp f` is self-adjoint for every `f : B.Alg`. -/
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

/-- `star (dirPropagator f) = bwdPropagator Φ f` when `Φ f = star f`. -/
theorem star_dirPropagator_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg}
    (hf : Φ f = star f) : star (dirPropagator f) = bwdPropagator Φ f := by
  rw [star_dirPropagator, ← hf, bwdPropagator_eq_dirPropagator]

/-- `star (bwdPropagator Φ f) = dirPropagator f` when `Φ f = star f`. -/
theorem star_bwdPropagator_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg}
    (hf : Φ f = star f) : star (bwdPropagator Φ f) = dirPropagator f := by
  rw [← star_dirPropagator_of_aut_eq_star hf, star_star]

/-- `starCausalPropagator f = causalPropagator Φ f` when `Φ f = star f`. -/
theorem starCausalPropagator_eq_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg}
    (hf : Φ f = star f) : starCausalPropagator f = causalPropagator Φ f := by
  unfold starCausalPropagator causalPropagator
  rw [star_dirPropagator_of_aut_eq_star hf]

/-- `symPropagator Φ f` is self-adjoint when `Φ f = star f`. -/
theorem isSelfAdjoint_symPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg}
    (hf : Φ f = star f) : IsSelfAdjoint (symPropagator Φ f) := by
  change star (dirPropagator f + bwdPropagator Φ f) = dirPropagator f + bwdPropagator Φ f
  rw [star_add, star_dirPropagator_of_aut_eq_star hf, star_bwdPropagator_of_aut_eq_star hf,
    add_comm]

/-- `hermitianCausalOp Φ f` is self-adjoint when `Φ f = star f`. -/
theorem isSelfAdjoint_hermitianCausalOp {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg}
    (hf : Φ f = star f) : IsSelfAdjoint (hermitianCausalOp Φ f) := by
  change star (Complex.I • (dirPropagator f - bwdPropagator Φ f)) =
    Complex.I • (dirPropagator f - bwdPropagator Φ f)
  rw [star_smul, star_sub, star_dirPropagator_of_aut_eq_star hf,
    star_bwdPropagator_of_aut_eq_star hf, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
    neg_sub]
