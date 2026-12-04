module

public import BoundedSystem.System

/-!
This module derives resolvent propagators on `B.Alg`:

- Forward resolvent propagator `dirPropagator f = Ring.inverse (1 - f)` with Dyson equations
  `dirPropagator f = 1 + f * dirPropagator f = 1 + dirPropagator f * f` and resolvent identity
  whenever `1 - f` is two-sided invertible.
- Square-zero evaluation `dirPropagator f = 1 + f` and norm bound `‖dirPropagator f‖ ≤ 1 + ‖f‖` for
  every `f * f = 0`.
- Time-reversed backward propagator `bwdPropagator Φ f = Φ (dirPropagator f)`, symmetric propagator
  `symPropagator`, Pauli–Jordan causal propagator `causalPropagator`, and Hermitian causal operator
  `hermitianCausalOp` with involution symmetries and self-adjointness.
-/

@[expose] public section

universe u

section GeneralPropagator

variable {B : BoundedSystem.{u}}

/-- Forward resolvent propagator `Ring.inverse (1 - f)` on `B.Alg`. -/
noncomputable def dirPropagator (f : B.Alg) : B.Alg :=
  Ring.inverse (1 - f)

theorem dirPropagator_zero : dirPropagator (0 : B.Alg) = 1 := by
  simp [dirPropagator]

theorem dirPropagator_eq_of_inv {f g : B.Alg}
    (hL : (1 - f) * g = 1) (hR : g * (1 - f) = 1) :
    dirPropagator f = g := by
  let u : B.Algˣ := ⟨1 - f, g, hL, hR⟩
  change Ring.inverse (u : B.Alg) = (↑u⁻¹ : B.Alg)
  exact Ring.inverse_unit u

theorem dirPropagator_mul_one_sub {f g : B.Alg}
    (hL : (1 - f) * g = 1) (hR : g * (1 - f) = 1) :
    dirPropagator f * (1 - f) = 1 := by
  rw [dirPropagator_eq_of_inv hL hR]; exact hR

theorem one_sub_mul_dirPropagator {f g : B.Alg}
    (hL : (1 - f) * g = 1) (hR : g * (1 - f) = 1) :
    (1 - f) * dirPropagator f = 1 := by
  rw [dirPropagator_eq_of_inv hL hR]; exact hL

theorem dirPropagator_dyson_left {f g : B.Alg}
    (hL : (1 - f) * g = 1) (hR : g * (1 - f) = 1) :
    dirPropagator f = 1 + f * dirPropagator f := by
  have h := one_sub_mul_dirPropagator hL hR
  rw [sub_mul, one_mul] at h; exact eq_add_of_sub_eq h

theorem dirPropagator_dyson_right {f g : B.Alg}
    (hL : (1 - f) * g = 1) (hR : g * (1 - f) = 1) :
    dirPropagator f = 1 + dirPropagator f * f := by
  have h := dirPropagator_mul_one_sub hL hR
  rw [mul_sub, mul_one] at h; exact eq_add_of_sub_eq h

theorem dirPropagator_sub {x y gx gy : B.Alg}
    (hxL : (1 - x) * gx = 1) (hxR : gx * (1 - x) = 1)
    (hyL : (1 - y) * gy = 1) (hyR : gy * (1 - y) = 1) :
    dirPropagator x - dirPropagator y =
      dirPropagator x * (x - y) * dirPropagator y := by
  have h1 := dirPropagator_mul_one_sub hxL hxR
  have h2 := one_sub_mul_dirPropagator hyL hyR
  have hdiff : (1 - y) - (1 - x) = x - y := by abel
  calc
    dirPropagator x - dirPropagator y
      = dirPropagator x * ((1 - y) * dirPropagator y) -
          (dirPropagator x * (1 - x)) * dirPropagator y := by rw [h1, h2, mul_one, one_mul]
    _ = dirPropagator x * ((1 - y) - (1 - x)) * dirPropagator y := by noncomm_ring
    _ = dirPropagator x * (x - y) * dirPropagator y := by rw [hdiff]

theorem inv_one_sub_of_sq_eq_zero {f : B.Alg} (hsq : f * f = 0) :
    ∃ g : B.Alg, (1 - f) * g = 1 ∧ g * (1 - f) = 1 :=
  ⟨1 + f,
    by calc (1 - f) * (1 + f) = 1 - f * f := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero],
    by calc (1 + f) * (1 - f) = 1 - f * f := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero]⟩

theorem dirPropagator_eq_one_add_of_sq_eq_zero {f : B.Alg} (hsq : f * f = 0) :
    dirPropagator f = 1 + f :=
  dirPropagator_eq_of_inv
    (by calc (1 - f) * (1 + f) = 1 - f * f := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero])
    (by calc (1 + f) * (1 - f) = 1 - f * f := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero])

theorem norm_dirPropagator_le_of_sq_eq_zero {f : B.Alg} (hsq : f * f = 0) :
    ‖dirPropagator f‖ ≤ 1 + ‖f‖ := by
  rw [dirPropagator_eq_one_add_of_sq_eq_zero hsq]
  calc ‖(1 : B.Alg) + f‖ ≤ ‖(1 : B.Alg)‖ + ‖f‖ := norm_add_le _ _
    _ = 1 + ‖f‖ := by rw [norm_one]

noncomputable def bwdPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) : B.Alg :=
  Φ (dirPropagator f)

noncomputable def symPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) : B.Alg :=
  dirPropagator f + bwdPropagator Φ f

noncomputable def causalPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) : B.Alg :=
  dirPropagator f - bwdPropagator Φ f

noncomputable def hermitianCausalOp (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) : B.Alg :=
  Complex.I • causalPropagator Φ f

theorem bwdPropagator_eq_dirPropagator (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (f : B.Alg) :
    bwdPropagator Φ f = dirPropagator (Φ f) := by
  unfold bwdPropagator dirPropagator
  have h1 : Φ (1 - f) = 1 - Φ f := by rw [map_sub, map_one]
  by_cases hu : IsUnit (1 - f)
  · rcases hu with ⟨u, hu⟩
    have hL : (1 - f) * (↑u⁻¹ : B.Alg) = 1 := by rw [← hu]; exact u.mul_inv
    have hR : (↑u⁻¹ : B.Alg) * (1 - f) = 1 := by rw [← hu]; exact u.inv_mul
    have hinv1 : Ring.inverse (1 - f) = (↑u⁻¹ : B.Alg) := by
      rw [← hu]; exact Ring.inverse_unit u
    have hL' : (1 - Φ f) * Φ (↑u⁻¹ : B.Alg) = 1 := by
      rw [← h1, ← map_mul, hL, map_one]
    have hR' : Φ (↑u⁻¹ : B.Alg) * (1 - Φ f) = 1 := by
      rw [← h1, ← map_mul, hR, map_one]
    let v : B.Algˣ := ⟨1 - Φ f, Φ (↑u⁻¹ : B.Alg), hL', hR'⟩
    rw [hinv1]; exact (Ring.inverse_unit v).symm
  · have hu' : ¬ IsUnit (1 - Φ f) := by
      intro ⟨v, hv⟩; apply hu
      refine ⟨⟨1 - f, Φ.symm (↑v⁻¹ : B.Alg), ?_, ?_⟩, rfl⟩
      · apply Φ.injective; change Φ _ = Φ _
        rw [map_mul, map_one, h1, Φ.apply_symm_apply, ← hv]; exact v.mul_inv
      · apply Φ.injective; change Φ _ = Φ _
        rw [map_mul, map_one, h1, Φ.apply_symm_apply, ← hv]; exact v.inv_mul
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

theorem star_dirPropagator (f : B.Alg) : star (dirPropagator f) = dirPropagator (star f) := by
  unfold dirPropagator
  have h1 : star (1 - f) = 1 - star f := by rw [star_sub, star_one]
  by_cases hu : IsUnit (1 - f)
  · rcases hu with ⟨u, hu⟩
    have hL : (1 - f) * (↑u⁻¹ : B.Alg) = 1 := by rw [← hu]; exact u.mul_inv
    have hR : (↑u⁻¹ : B.Alg) * (1 - f) = 1 := by rw [← hu]; exact u.inv_mul
    have hinv1 : Ring.inverse (1 - f) = (↑u⁻¹ : B.Alg) := by
      rw [← hu]; exact Ring.inverse_unit u
    have hL' : (1 - star f) * star (↑u⁻¹ : B.Alg) = 1 := by
      rw [← h1, ← star_mul, hR, star_one]
    have hR' : star (↑u⁻¹ : B.Alg) * (1 - star f) = 1 := by
      rw [← h1, ← star_mul, hL, star_one]
    let v : B.Algˣ := ⟨1 - star f, star (↑u⁻¹ : B.Alg), hL', hR'⟩
    rw [hinv1]; exact (Ring.inverse_unit v).symm
  · have hu' : ¬ IsUnit (1 - star f) := by
      intro ⟨v, hv⟩; apply hu
      refine ⟨⟨1 - f, star (↑v⁻¹ : B.Alg), ?_, ?_⟩, rfl⟩
      · have h := congrArg star (show (↑v⁻¹ : B.Alg) * (1 - star f) = 1 by
          rw [← hv]; exact v.inv_mul)
        simpa [star_mul, star_sub] using h
      · have h := congrArg star (show (1 - star f) * (↑v⁻¹ : B.Alg) = 1 by
          rw [← hv]; exact v.mul_inv)
        simpa [star_mul, star_sub] using h
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', star_zero]

theorem aut_symPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, Φ (Φ x) = x) (f : B.Alg) :
    Φ (symPropagator Φ f) = symPropagator Φ f := by
  unfold symPropagator bwdPropagator; rw [map_add, hinv, add_comm]

theorem aut_causalPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, Φ (Φ x) = x) (f : B.Alg) :
    Φ (causalPropagator Φ f) = -causalPropagator Φ f := by
  unfold causalPropagator bwdPropagator; rw [map_sub, hinv, neg_sub]

theorem aut_hermitianCausalOp {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : ∀ x, Φ (Φ x) = x) (f : B.Alg) :
    Φ (hermitianCausalOp Φ f) = -hermitianCausalOp Φ f := by
  unfold hermitianCausalOp; rw [map_smul, aut_causalPropagator hinv, smul_neg]

theorem star_dirPropagator_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = star f) :
    star (dirPropagator f) = bwdPropagator Φ f := by
  rw [bwdPropagator_eq_dirPropagator, hf, star_dirPropagator]

theorem star_bwdPropagator_of_aut_eq_star {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = star f) :
    star (bwdPropagator Φ f) = dirPropagator f := by
  have h := congrArg star (star_dirPropagator_of_aut_eq_star hf)
  simpa only [star_star] using h.symm

theorem isSelfAdjoint_symPropagator {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = star f) :
    IsSelfAdjoint (symPropagator Φ f) := by
  change star (dirPropagator f + bwdPropagator Φ f) = dirPropagator f + bwdPropagator Φ f
  rw [star_add, star_dirPropagator_of_aut_eq_star hf, star_bwdPropagator_of_aut_eq_star hf,
    add_comm]

theorem isSelfAdjoint_hermitianCausalOp {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} {f : B.Alg} (hf : Φ f = star f) :
    IsSelfAdjoint (hermitianCausalOp Φ f) := by
  change star (Complex.I • (dirPropagator f - bwdPropagator Φ f)) =
    Complex.I • (dirPropagator f - bwdPropagator Φ f)
  rw [star_smul, Complex.star_def, Complex.conj_I, star_sub,
    star_dirPropagator_of_aut_eq_star hf, star_bwdPropagator_of_aut_eq_star hf,
    neg_smul, ← smul_neg, neg_sub]

/-- Resolvent propagator `Ring.inverse (u - f)` relative to a reference scale `u : B.Alg`. -/
noncomputable def resolventPropagator (u f : B.Alg) : B.Alg :=
  Ring.inverse (u - f)

theorem resolventPropagator_one (f : B.Alg) :
    resolventPropagator (1 : B.Alg) f = dirPropagator f :=
  rfl

/-- `(u - f)⁻¹ = v + v * f * v` for square-zero `f` commuting with `v = u⁻¹`. -/
theorem resolventPropagator_eq_of_sq_eq_zero {u v f : B.Alg}
    (huv : u * v = 1) (hvu : v * u = 1) (hcomm : Commute v f) (hsq : f * f = 0) :
    resolventPropagator u f = v + v * f * v := by
  have hL : (u - f) * (v + v * f * v) = 1 := by
    have hfv : f * v = v * f := hcomm.eq.symm
    calc (u - f) * (v + v * f * v)
        = u * v + (u * v) * f * v - f * v - (f * v) * f * v := by
          simp only [sub_mul, mul_add, mul_assoc]; abel
      _ = 1 + f * v - f * v - v * (f * f) * v := by
          rw [huv, one_mul, hfv]; simp only [mul_assoc]
      _ = 1 := by rw [hsq, mul_zero, zero_mul, sub_zero, add_sub_cancel_right]
  have hR : (v + v * f * v) * (u - f) = 1 := by
    have hfv : f * v = v * f := hcomm.eq.symm
    calc (v + v * f * v) * (u - f)
        = v * u - v * f + v * f * (v * u) - v * (f * v) * f := by
          simp only [add_mul, mul_sub, mul_assoc]; abel
      _ = 1 - v * f + v * f - v * v * (f * f) := by
          rw [hvu, mul_one, hfv]; simp only [mul_assoc]
      _ = 1 := by rw [hsq, mul_zero, sub_zero, sub_add_cancel]
  let w : B.Algˣ := ⟨u - f, v + v * f * v, hL, hR⟩
  exact Ring.inverse_unit w

/-- Left Schwinger–Dyson resolvent identity `G = v + v * f * G` for `G = resolventPropagator u f`
and `v * u = 1`. -/
theorem resolventPropagator_schwinger_dyson_left {u v f g : B.Alg}
    (hvu : v * u = 1) (hL : (u - f) * g = 1) (hR : g * (u - f) = 1) :
    resolventPropagator u f = v + v * f * resolventPropagator u f := by
  let w : B.Algˣ := ⟨u - f, g, hL, hR⟩
  have hg : resolventPropagator u f = g := Ring.inverse_unit w
  rw [hg]
  have hm := congrArg (v * ·) hL
  rw [mul_one, ← mul_assoc, mul_sub, hvu, sub_mul, one_mul] at hm
  exact eq_add_of_sub_eq hm

/-- Automorphism covariance of `resolventPropagator u f`. -/
theorem resolventPropagator_starAlgEquiv (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (u f : B.Alg) :
    Φ (resolventPropagator u f) = resolventPropagator (Φ u) (Φ f) := by
  unfold resolventPropagator
  have h1 : Φ (u - f) = Φ u - Φ f := map_sub Φ u f
  by_cases hu : IsUnit (u - f)
  · rcases hu with ⟨w, hw⟩
    have hL : (u - f) * (↑w⁻¹ : B.Alg) = 1 := by rw [← hw]; exact w.mul_inv
    have hR : (↑w⁻¹ : B.Alg) * (u - f) = 1 := by rw [← hw]; exact w.inv_mul
    have hinv1 : Ring.inverse (u - f) = (↑w⁻¹ : B.Alg) := by rw [← hw]; exact Ring.inverse_unit w
    have hL' : (Φ u - Φ f) * Φ (↑w⁻¹ : B.Alg) = 1 := by rw [← h1, ← map_mul, hL, map_one]
    have hR' : Φ (↑w⁻¹ : B.Alg) * (Φ u - Φ f) = 1 := by rw [← h1, ← map_mul, hR, map_one]
    let v : B.Algˣ := ⟨Φ u - Φ f, Φ (↑w⁻¹ : B.Alg), hL', hR'⟩
    rw [hinv1]
    exact (Ring.inverse_unit v).symm
  · have hu' : ¬ IsUnit (Φ u - Φ f) := by
      intro ⟨v, hv⟩
      apply hu
      refine ⟨⟨u - f, Φ.symm (↑v⁻¹ : B.Alg), ?_, ?_⟩, rfl⟩
      · have hL' : (Φ u - Φ f) * (↑v⁻¹ : B.Alg) = 1 := by rw [← hv]; exact v.mul_inv
        simpa [map_mul, map_sub, map_one, Φ.symm_apply_apply] using congrArg Φ.symm hL'
      · have hR' : (↑v⁻¹ : B.Alg) * (Φ u - Φ f) = 1 := by rw [← hv]; exact v.inv_mul
        simpa [map_mul, map_sub, map_one, Φ.symm_apply_apply] using congrArg Φ.symm hR'
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

end GeneralPropagator
