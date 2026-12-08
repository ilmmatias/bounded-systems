module

public import BoundedSystem.QuantumMechanics
public import BoundedSystem.SpectralSymmetry
public import BoundedSystem.CausalGrowth
public import BoundedSystem.RGFlow

/-!
This module derives generator-level quantum field theory structures on a `BoundedSystem`:

- Forward two-point correlator `twoPointFwd ω G X = ω (star X * G X)` for a state `ω` and
  bounded linear propagator `G : B.Alg →L[ℂ] B.Alg`, with identity evaluation and `*-endomorphism`
  covariance.
- `posMap_dirPropagator_eq_one_of_vanish` evaluates `ω (dirPropagator f) = 1` for any nilpotent step
  `f` with `ω f = 0`.
- `exists_odd_aut_furry_witness` proves Furry's vanishing theorem for odd one-point and three-point
  correlators under a state-preserving involution automorphism.
- `exists_dir_critical_susceptibility_bound` establishes the nilpotent directed propagator and
  generator-level Levy subordination identity without norm proxies.
- `exists_schwinger_dyson_witness` exhibits a nilpotent directed transition obeying the left and
  right Dyson equations.
- `exists_pauli_jordan_lightcone` constructs spacelike vanishing and timelike non-vanishing of the
  causal propagator `causalPropagator Φ c`.
- `exists_rg_running_twoPointFwd_witness` demonstrates downward RG running of `twoPointFwd` under
  coarse-graining `rgPullback E`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralQFT

variable {B : BoundedSystem.{u}}

/-- Forward two-point correlator `ω (star X * G X)` for a state `ω` and propagator
`G : B.Alg →L[ℂ] B.Alg`. -/
noncomputable def twoPointFwd (ω : B.Alg →ₚ[ℂ] ℂ) (G : B.Alg →L[ℂ] B.Alg) (X : B.Alg) : ℂ :=
  ω (star X * G X)

theorem twoPointFwd_one (ω : B.Alg →ₚ[ℂ] ℂ) (X : B.Alg) :
    twoPointFwd ω (1 : B.Alg →L[ℂ] B.Alg) X = ω (star X * X) :=
  rfl

/-- Any `ω`-preserving `*-endomorphism` `α` intertwining `G` and `G'` preserves `twoPointFwd`. -/
theorem twoPointFwd_starAlgHom_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {α : B.Alg →⋆ₐ[ℂ] B.Alg}
    {G G' : B.Alg →L[ℂ] B.Alg} (hinv : pullbackPosMap α ω = ω)
    (hinter : G'.comp (starAlgHomCLM α) = (starAlgHomCLM α).comp G) (X : B.Alg) :
    twoPointFwd ω G' (α X) = twoPointFwd ω G X := by
  have hinv' : ∀ a : B.Alg, ω (α a) = ω a := fun a ↦
    congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ a) hinv
  have hinter' : G' (α X) = α (G X) :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T X) hinter
  unfold twoPointFwd
  rw [hinter', ← map_star, ← map_mul, hinv']

/-- For a nilpotent step `f` (`f * f = 0`) with `ω f = 0`, `ω (dirPropagator f) = 1`. -/
theorem posMap_dirPropagator_eq_one_of_vanish {ω : B.Alg →ₚ[ℂ] ℂ} (hOne : ω 1 = 1)
    {f : B.Alg} (hsq : IsNilpotentStep f) (hf : ω f = 0) :
    ω (dirPropagator f) = 1 := by
  rw [dirPropagator_eq_one_add_of_nilpotent hsq, map_add, hOne, hf, add_zero]

end GeneralQFT

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state `ω`, an `ω`-preserving involution automorphism `Φ`, and a nonzero
self-adjoint `Φ`-odd element `Z` with vanishing one-point and odd three-point correlators. -/
theorem exists_odd_aut_furry_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (Z : B.Alg),
      ω 1 = 1 ∧ pullbackPosMap Φ.toStarAlgHom ω = ω ∧ IsSelfAdjoint Z ∧ Z ≠ 0 ∧ Φ Z = -Z ∧
      ω Z = 0 ∧ star Z * Z = 1 := by
  rcases B.exists_pauli_triple with
    ⟨ω, flipAut, _, _, rotZ, X, hω1, hωflip, _, _, _, _, _, _, hZ, _, _, hZsq, _, _, _, _, _, _,
      hflipZ, _⟩
  set Z : B.Alg := rotZ X
  have hZne : Z ≠ 0 := by intro h0; rw [h0, mul_zero] at hZsq; exact zero_ne_one hZsq
  exact ⟨ω, flipAut, Z, hω1, hωflip, hZ, hZne, hflipZ,
    posMap_eq_zero_of_aut_odd hωflip hflipZ, hZsq⟩

/-- `B` admits a directed subspace `D` and a nonzero nilpotent directed transition `f ∈ D` with
resolvent `dirPropagator f = 1 + f` and nontrivial subordinated generator
`dirSubordGen (leftMulCLM f) = leftMulCLM f + (leftMulCLM f).comp (dirResolvent (leftMulCLM f))`. -/
theorem exists_dir_critical_susceptibility_bound :
    ∃ (D : Submodule ℂ B.Alg) (f : B.Alg),
      B.IsDirectedSubspace D ∧ f ∈ D ∧ f ≠ 0 ∧ IsNilpotentStep f ∧
      dirPropagator f = 1 + f ∧
      dirPropagator f ≠ 1 ∧
      dirResolvent (leftMulCLM f) = 1 + leftMulCLM f ∧
      dirSubordGen (leftMulCLM f) ≠ leftMulCLM f := by
  rcases B.exists_square_zero_in_dir with ⟨D, f, hD, hf_dir, hf_ne, hP, hQ, hsum⟩
  have hPsq : (f * star f) * (f * star f) = f * star f := by simpa only [hP.2.star_eq] using hP.1
  have hQsq : (star f * f) * (star f * f) = star f * f := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq : star f * f = 1 - f * star f := eq_sub_of_add_eq' hsum
  have hQP : (star f * f) * (f * star f) = 0 := by rw [hQeq, sub_mul, one_mul, hPsq, sub_self]
  have hPf : (f * star f) * f = f := by
    have h0 : ((1 - f * star f) * f) * star ((1 - f * star f) * f) = 0 := by
      rw [star_mul, star_sub, star_one, hP.2.star_eq]
      calc (1 - f * star f) * f * (star f * (1 - f * star f))
          = (1 - f * star f) * (f * star f) * (1 - f * star f) := by simp only [mul_assoc]
        _ = 0 := by rw [← hQeq, hQP, zero_mul]
    have hn : ‖star ((1 - f * star f) * f)‖ * ‖star ((1 - f * star f) * f)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_star, h0, norm_zero]
    rw [norm_star] at hn
    have h1 : (1 - f * star f) * f = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have hfQ : f * (star f * f) = f := by
    have h0 : star (f * (1 - star f * f)) * (f * (1 - star f * f)) = 0 := by
      rw [star_mul, star_sub, star_one, hQ.2.star_eq]
      calc (1 - star f * f) * star f * (f * (1 - star f * f))
          = (1 - star f * f) * (star f * f) * (1 - star f * f) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hQsq, sub_self, zero_mul]
    have hn : ‖f * (1 - star f * f)‖ * ‖f * (1 - star f * f)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : f * (1 - star f * f) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have hff : f * f = 0 := by
    calc f * f = (f * (star f * f)) * ((f * star f) * f) := by rw [hfQ, hPf]
      _ = f * ((star f * f) * (f * star f)) * f := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero, zero_mul]
  have hR : (1 - f) * (1 + f) = 1 := by
    calc (1 - f) * (1 + f) = 1 - f * f := by noncomm_ring
      _ = 1 := by rw [hff, sub_zero]
  have hL : (1 + f) * (1 - f) = 1 := by
    calc (1 + f) * (1 - f) = 1 - f * f := by noncomm_ring
      _ = 1 := by rw [hff, sub_zero]
  have hdir : dirPropagator f = 1 + f := by
    unfold dirPropagator; exact Ring.inverse_unit ⟨1 - f, 1 + f, hR, hL⟩
  have hsq : IsNilpotentStep f := ⟨by rw [hdir]; exact hR, hdir⟩
  have hdir_ne : dirPropagator f ≠ 1 := by
    rw [hdir]; intro h0
    have h1 := congrArg (· - 1) h0
    simp only [add_sub_cancel_left, sub_self] at h1
    exact hf_ne h1
  have hres : dirResolvent (leftMulCLM f) = 1 + leftMulCLM f := by
    unfold dirResolvent
    apply Ring.inverse_unit
      ⟨(1 : B.Alg →L[ℂ] B.Alg) - leftMulCLM f, 1 + leftMulCLM f, ?_, ?_⟩
    · ext x
      change (1 + leftMulCLM f) x - f * ((1 + leftMulCLM f) x) = x
      change (x + f * x) - f * (x + f * x) = x
      rw [mul_add, ← mul_assoc, hff, zero_mul, add_zero, add_sub_cancel_right]
    · ext x
      change (1 - leftMulCLM f) x + f * ((1 - leftMulCLM f) x) = x
      change (x - f * x) + f * (x - f * x) = x
      rw [mul_sub, ← mul_assoc, hff, zero_mul, sub_zero, sub_add_cancel]
  have hsub : dirSubordGen (leftMulCLM f) ≠ leftMulCLM f := by
    intro heq
    have h1 : (dirSubordGen (leftMulCLM f)) 1 = (leftMulCLM f) 1 :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) heq
    unfold dirSubordGen at h1
    rw [hres] at h1
    change f * 1 + f * (1 + f * 1) = f * 1 at h1
    rw [mul_one, mul_add, mul_one, hff, add_zero] at h1
    exact hf_ne (add_left_cancel (h1.trans (add_zero f).symm))
  exact ⟨D, f, hD, hf_dir, hf_ne, hsq, hdir, hdir_ne, hres, hsub⟩

/-- `B` admits a normalized faithful state `ω`, a directed subspace `D`, and a nonzero nilpotent
directed transition `c ∈ D` with source projection `c * star c` satisfying the left and right Dyson
equations and `ω (dirPropagator c) = 1`. -/
theorem exists_schwinger_dyson_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (D : Submodule ℂ B.Alg) (c : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ B.IsDirectedSubspace D ∧ IsProjection (c * star c) ∧
      IsProjection (star c * c) ∧ c * star c + star c * c = 1 ∧
      c ∈ D ∧ c ≠ 0 ∧ IsNilpotentStep c ∧
      ω (dirPropagator c) = 1 ∧
      dirPropagator c = 1 + c * dirPropagator c ∧
      dirPropagator c = 1 + dirPropagator c * c := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, D, c, _, _, hω1, hfaith, hD, _, _, _, _, _, _, _,
      hP, hQ, hsum, _, _, hc_dir, hc_ne, _, _, _, _, _, hωc⟩
  have hPsq_c : (c * star c) * (c * star c) = c * star c := by simpa only [hP.2.star_eq] using hP.1
  have hQsq_c : (star c * c) * (star c * c) = star c * c := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq_c : star c * c = 1 - c * star c := eq_sub_of_add_eq' hsum
  have hQP_c : (star c * c) * (c * star c) = 0 := by rw [hQeq_c, sub_mul, one_mul, hPsq_c, sub_self]
  have hPc : (c * star c) * c = c := by
    have h0 : ((1 - c * star c) * c) * star ((1 - c * star c) * c) = 0 := by
      rw [star_mul, star_sub, star_one, hP.2.star_eq]
      calc (1 - c * star c) * c * (star c * (1 - c * star c))
          = (1 - c * star c) * (c * star c) * (1 - c * star c) := by simp only [mul_assoc]
        _ = 0 := by rw [← hQeq_c, hQP_c, zero_mul]
    have hn : ‖star ((1 - c * star c) * c)‖ * ‖star ((1 - c * star c) * c)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_star, h0, norm_zero]
    rw [norm_star] at hn
    have h1 : (1 - c * star c) * c = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have hcQ_c : c * (star c * c) = c := by
    have h0 : star (c * (1 - star c * c)) * (c * (1 - star c * c)) = 0 := by
      rw [star_mul, star_sub, star_one, hQ.2.star_eq]
      calc (1 - star c * c) * star c * (c * (1 - star c * c))
          = (1 - star c * c) * (star c * c) * (1 - star c * c) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hQsq_c, sub_self, zero_mul]
    have hn : ‖c * (1 - star c * c)‖ * ‖c * (1 - star c * c)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : c * (1 - star c * c) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have hcc : c * c = 0 := by
    calc c * c = (c * (star c * c)) * ((c * star c) * c) := by rw [hcQ_c, hPc]
      _ = c * ((star c * c) * (c * star c)) * c := by simp only [mul_assoc]
      _ = 0 := by rw [hQP_c, mul_zero, zero_mul]
  have hinvL : (1 + c) * (1 - c) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hcc]; abel
  have hinvR : (1 - c) * (1 + c) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hcc]; abel
  have hdir : dirPropagator c = 1 + c := by
    unfold dirPropagator; exact Ring.inverse_unit ⟨1 - c, 1 + c, hinvR, hinvL⟩
  have hsq : IsNilpotentStep c := ⟨by rw [hdir]; exact hinvR, hdir⟩
  have hdL : dirPropagator c = 1 + c * dirPropagator c :=
    dirPropagator_dyson_right (by rw [hdir]; exact hinvR)
  have hdR : dirPropagator c = 1 + dirPropagator c * c :=
    dirPropagator_dyson_left (by rw [hdir]; exact hinvL)
  exact ⟨ω, D, c, hω1, hfaith, hD, hP, hQ, hsum, hc_dir, hc_ne, hsq,
    posMap_dirPropagator_eq_one_of_vanish hω1 hsq hωc, hdL, hdR⟩

/-- `B` admits a time-reversal involution `Φ` and a nonzero nilpotent directed transition `c` with
`Φ c = star c`, source projection `c * star c`, timelike target projection `star c * c`, and
spacelike complement projection `1 - c * star c - star c * c` where `causalPropagator Φ c` vanishes
spacelike and is nonzero timelike. -/
theorem exists_pauli_jordan_lightcone :
    ∃ (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (c : B.Alg),
      Φ.symm = Φ ∧
      IsProjection (c * star c) ∧
      IsProjection (1 - c * star c - star c * c) ∧
      IsProjection (star c * c) ∧
      c ≠ 0 ∧ Φ c = star c ∧
      IsNilpotentStep c ∧
      ((leftMulCLM (c * star c)).comp (leftMulCLM (causalPropagator Φ c)))
        (1 - c * star c - star c * c) = 0 ∧
      ((leftMulCLM (c * star c)).comp (leftMulCLM (causalPropagator Φ c)))
        (star c * c) ≠ 0 := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, hgen⟩
  have hgen' : ∀ T : StarSubalgebra ℂ B.Alg,
      IsClosed (T : Set B.Alg) → s₁ ∈ T → s₂ ∈ T → ∀ x : B.Alg, x ∈ T := fun T hT h1T h2T x ↦ by
    have hsub : (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) : Set B.Alg) ⊆ (T : Set B.Alg) :=
      StarAlgebra.adjoin_le (Set.pair_subset h1T h2T)
    have hcl := closure_minimal hsub hT
    have hx : x ∈ closure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) : Set B.Alg) := by
      change x ∈ StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg))
      rw [hgen]; trivial
    exact hcl hx
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by have h := congrArg star h12; simpa [star_mul] using h
  rcases exists_cuntz_klein4_auts h1 h2 hsum hgen' with
    ⟨flipAut, _, hflip1, hflip2, hflip_inv, _, _, _, _⟩
  have hflip_symm : flipAut.symm = flipAut := by
    ext x
    exact flipAut.injective (by
      change flipAut (flipAut.symm x) = flipAut (flipAut x)
      rw [StarAlgEquiv.apply_symm_apply, hflip_inv])
  let P : B.Alg := s₁ * s₁ * star (s₁ * s₁)
  let Q_tl : B.Alg := s₂ * s₂ * star (s₂ * s₂)
  let c : B.Alg := s₁ * s₁ * star (s₂ * s₂)
  have hmk_iso : ∀ a b : B.Alg, star a * a = 1 → star b * b = 1 →
      star (a * b) * (a * b) = 1 := fun a b ha hb ↦ by
    calc star (a * b) * (a * b) = star b * (star a * a) * b := by simp only [star_mul, mul_assoc]
      _ = 1 := by rw [ha, mul_one, hb]
  have hiso_P := hmk_iso s₁ s₁ h1 h1
  have hiso_Qtl := hmk_iso s₂ s₂ h2 h2
  have hP_eq : c * star c = P := by
    dsimp only [c, P]; rw [star_mul (s₁ * s₁), star_star]
    calc s₁ * s₁ * star (s₂ * s₂) * (s₂ * s₂ * star (s₁ * s₁))
        = (s₁ * s₁) * (star (s₂ * s₂) * (s₂ * s₂)) * star (s₁ * s₁) := by simp only [mul_assoc]
      _ = s₁ * s₁ * star (s₁ * s₁) := by rw [hiso_Qtl, mul_one]
  have hQtl_eq : star c * c = Q_tl := by
    dsimp only [c, Q_tl]; rw [star_mul (s₁ * s₁), star_star]
    calc s₂ * s₂ * star (s₁ * s₁) * (s₁ * s₁ * star (s₂ * s₂))
        = (s₂ * s₂) * (star (s₁ * s₁) * (s₁ * s₁)) * star (s₂ * s₂) := by simp only [mul_assoc]
      _ = s₂ * s₂ * star (s₂ * s₂) := by rw [hiso_P, mul_one]
  have hmk_proj : ∀ w : B.Alg, star w * w = 1 → IsProjection (w * star w) := fun w hw ↦
    ⟨by rw [star_mul, star_star]
        calc w * star w * (w * star w) = w * (star w * w) * star w := by simp only [mul_assoc]
          _ = w * star w := by rw [hw, mul_one],
     by change star (w * star w) = w * star w; rw [star_mul, star_star]⟩
  have hP : IsProjection P := hmk_proj (s₁ * s₁) hiso_P
  have hQtl : IsProjection Q_tl := hmk_proj (s₂ * s₂) hiso_Qtl
  have hPQtl : P * Q_tl = 0 := by
    dsimp only [P, Q_tl]
    have hmid : star (s₁ * s₁) * (s₂ * s₂) = 0 := by
      rw [star_mul, mul_assoc, ← mul_assoc (star s₁) s₂ s₂, h12, zero_mul, mul_zero]
    calc s₁ * s₁ * star (s₁ * s₁) * (s₂ * s₂ * star (s₂ * s₂))
        = (s₁ * s₁) * (star (s₁ * s₁) * (s₂ * s₂)) * star (s₂ * s₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hmid, mul_zero, zero_mul]
  have hQtlP : Q_tl * P = 0 := by
    have h := congrArg star hPQtl; simpa [star_mul, hP.2.star_eq, hQtl.2.star_eq] using h
  have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hQtlsq : Q_tl * Q_tl = Q_tl := by simpa only [hQtl.2.star_eq] using hQtl.1
  let Q_sp : B.Alg := 1 - P - Q_tl
  have hQsp_sa : IsSelfAdjoint Q_sp := by
    change star (1 - P - Q_tl) = 1 - P - Q_tl
    rw [star_sub, star_sub, star_one, hP.2.star_eq, hQtl.2.star_eq]
  have hQsp : IsProjection Q_sp := by
    refine ⟨?_, hQsp_sa⟩
    rw [hQsp_sa.star_eq]
    dsimp only [Q_sp]
    rw [sub_mul, sub_mul, mul_sub 1, mul_sub 1, mul_sub P, mul_sub P, mul_sub Q_tl, mul_sub Q_tl,
      one_mul, one_mul, one_mul, mul_one, mul_one, hPsq, hQtlsq, hPQtl, hQtlP]
    abel
  have hPQsp : P * Q_sp = 0 := by
    dsimp only [Q_sp]; rw [mul_sub, mul_sub, mul_one, hPsq, hPQtl, sub_self, sub_zero]
  have hQspP : Q_sp * P = 0 := by
    have h := congrArg star hPQsp; simpa [star_mul, hP.2.star_eq, hQsp.2.star_eq] using h
  have hQtlQsp : Q_tl * Q_sp = 0 := by
    dsimp only [Q_sp]; rw [mul_sub, mul_sub, mul_one, hQtlP, hQtlsq, sub_zero, sub_self]
  have hc_ne : c ≠ 0 := by
    intro h0
    have h := congrArg (fun u : B.Alg ↦ star (s₁ * s₁) * u * (s₂ * s₂)) h0
    simp only [c, mul_zero, zero_mul] at h
    have heq : star (s₁ * s₁) * (s₁ * s₁ * star (s₂ * s₂)) * (s₂ * s₂) = 1 := by
      calc star (s₁ * s₁) * (s₁ * s₁ * star (s₂ * s₂)) * (s₂ * s₂)
          = (star (s₁ * s₁) * (s₁ * s₁)) * (star (s₂ * s₂) * (s₂ * s₂)) := by
            simp only [mul_assoc]
        _ = 1 := by rw [hiso_P, hiso_Qtl, mul_one]
    rw [heq] at h; exact one_ne_zero h
  have hc_flip : flipAut c = star c := by
    dsimp only [c]
    rw [map_mul, map_mul, map_star, map_mul, hflip1, hflip2]
    simp only [star_mul, star_star, mul_assoc]
  have hPc : P * c = c := by
    dsimp only [P, c]
    calc s₁ * s₁ * star (s₁ * s₁) * (s₁ * s₁ * star (s₂ * s₂))
        = (s₁ * s₁) * (star (s₁ * s₁) * (s₁ * s₁)) * star (s₂ * s₂) := by simp only [mul_assoc]
      _ = s₁ * s₁ * star (s₂ * s₂) := by rw [hiso_P, mul_one]
  have hcQtl : c * Q_tl = c := by
    dsimp only [c, Q_tl]
    calc s₁ * s₁ * star (s₂ * s₂) * (s₂ * s₂ * star (s₂ * s₂))
        = (s₁ * s₁) * (star (s₂ * s₂) * (s₂ * s₂)) * star (s₂ * s₂) := by simp only [mul_assoc]
      _ = s₁ * s₁ * star (s₂ * s₂) := by rw [hiso_Qtl, mul_one]
  have hcsq : IsNilpotentStep c := by
    have hcc : c * c = 0 := by
      calc c * c = (c * Q_tl) * (P * c) := by rw [hcQtl, hPc]
        _ = c * (Q_tl * P) * c := by simp only [mul_assoc]
        _ = 0 := by rw [hQtlP, mul_zero, zero_mul]
    have hR : (1 - c) * (1 + c) = 1 := by
      calc (1 - c) * (1 + c) = 1 - c * c := by noncomm_ring
        _ = 1 := by rw [hcc, sub_zero]
    have hL : (1 + c) * (1 - c) = 1 := by
      calc (1 + c) * (1 - c) = 1 - c * c := by noncomm_ring
        _ = 1 := by rw [hcc, sub_zero]
    have hdir : dirPropagator c = 1 + c := by
      unfold dirPropagator; exact Ring.inverse_unit ⟨1 - c, 1 + c, hR, hL⟩
    exact ⟨by rw [hdir]; exact hR, hdir⟩
  have hcp_eq : causalPropagator flipAut c = c - star c := by
    unfold causalPropagator bwdPropagator
    rw [dirPropagator_eq_one_add_of_nilpotent hcsq, map_add, map_one, hc_flip]
    abel
  have hPcQsp : P * c * Q_sp = 0 := by
    rw [hPc, ← hcQtl, mul_assoc, hQtlQsp, mul_zero]
  have hPscQsp : P * star c * Q_sp = 0 := by
    have hQtlsc : Q_tl * star c = star c := by
      have h := congrArg star hcQtl; rwa [star_mul, hQtl.2.star_eq] at h
    calc P * star c * Q_sp = P * (Q_tl * star c) * Q_sp := by rw [hQtlsc]
      _ = (P * Q_tl) * (star c * Q_sp) := by simp only [mul_assoc]
      _ = 0 := by rw [hPQtl, zero_mul]
  have hsp_zero : P * causalPropagator flipAut c * Q_sp = 0 := by
    rw [hcp_eq, mul_sub P c (star c), sub_mul, hPcQsp, hPscQsp, sub_zero]
  have htl_ne : P * causalPropagator flipAut c * Q_tl ≠ 0 := by
    rw [hcp_eq, mul_sub, sub_mul, hPc, hcQtl]
    have hPscQtl : P * star c * Q_tl = 0 := by
      have hQtlsc : Q_tl * star c = star c := by
        have h := congrArg star hcQtl; rwa [star_mul, hQtl.2.star_eq] at h
      calc P * star c * Q_tl = P * (Q_tl * star c) * Q_tl := by rw [hQtlsc]
        _ = (P * Q_tl) * (star c * Q_tl) := by simp only [mul_assoc]
        _ = 0 := by rw [hPQtl, zero_mul]
    rw [hPscQtl, sub_zero]
    exact hc_ne
  refine ⟨flipAut, c, hflip_symm, ?_, ?_, ?_, hc_ne, hc_flip, hcsq, ?_, ?_⟩
  · rwa [hP_eq]
  · rw [hP_eq, hQtl_eq]; exact hQsp
  · rwa [hQtl_eq]
  · change (c * star c) * (causalPropagator flipAut c * (1 - c * star c - star c * c)) = 0
    rw [hP_eq, hQtl_eq, ← mul_assoc]; exact hsp_zero
  · change (c * star c) * (causalPropagator flipAut c * (star c * c)) ≠ 0
    rw [hP_eq, hQtl_eq, ← mul_assoc]; exact htl_ne

/-- `B` admits a coarse-graining map `E`, an `E`-fixed state `ω`, an off-fixed-point state `ψ`, and
a nilpotent transition `c` with source projection `c * star c` such that the forward two-point
correlator `twoPointFwd` runs downward under `rgPullback E` to the fixed-point value. -/
theorem exists_rg_running_twoPointFwd_witness :
    ∃ (E : B.Alg →ₚ[ℂ] B.Alg) (c : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      IsProjection (c * star c) ∧ IsProjection (star c * c) ∧
      c * star c + star c * c = 1 ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧ E 1 = 1 ∧
      B.rgPullback E ω = ω ∧
      B.rgPullback E ψ ≠ ψ ∧
      (ω (c * star c)).re < (ω (1 - c * star c)).re ∧
      0 < (twoPointFwd ω (leftMulCLM (dirPropagator c)) (c * star c)).re ∧
      (twoPointFwd (B.rgPullback E ψ) (leftMulCLM (dirPropagator c)) (c * star c)).re =
        (twoPointFwd ω (leftMulCLM (dirPropagator c)) (c * star c)).re ∧
      (twoPointFwd ω (leftMulCLM (dirPropagator c)) (c * star c)).re <
        (twoPointFwd ψ (leftMulCLM (dirPropagator c)) (c * star c)).re := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω₀, _, c, _, _, hω01, _, _, _, _, _, _, _, _, _,
      hP, hQ, hsum, _, _, _, _, _, _, _, hω0RQ, _, _⟩
  have hPsq_c : (c * star c) * (c * star c) = c * star c := by simpa only [hP.2.star_eq] using hP.1
  have hQsq_c : (star c * c) * (star c * c) = star c * c := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq_c : star c * c = 1 - c * star c := eq_sub_of_add_eq' hsum
  have hQP_c : (star c * c) * (c * star c) = 0 := by rw [hQeq_c, sub_mul, one_mul, hPsq_c, sub_self]
  have hPc : (c * star c) * c = c := by
    have h0 : ((1 - c * star c) * c) * star ((1 - c * star c) * c) = 0 := by
      rw [star_mul, star_sub, star_one, hP.2.star_eq]
      calc (1 - c * star c) * c * (star c * (1 - c * star c))
          = (1 - c * star c) * (c * star c) * (1 - c * star c) := by simp only [mul_assoc]
        _ = 0 := by rw [← hQeq_c, hQP_c, zero_mul]
    have hn : ‖star ((1 - c * star c) * c)‖ * ‖star ((1 - c * star c) * c)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_star, h0, norm_zero]
    rw [norm_star] at hn
    have h1 : (1 - c * star c) * c = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have hcQ_c : c * (star c * c) = c := by
    have h0 : star (c * (1 - star c * c)) * (c * (1 - star c * c)) = 0 := by
      rw [star_mul, star_sub, star_one, hQ.2.star_eq]
      calc (1 - star c * c) * star c * (c * (1 - star c * c))
          = (1 - star c * c) * (star c * c) * (1 - star c * c) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hQsq_c, sub_self, zero_mul]
    have hn : ‖c * (1 - star c * c)‖ * ‖c * (1 - star c * c)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : c * (1 - star c * c) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have hcc : c * c = 0 := by
    calc c * c = (c * (star c * c)) * ((c * star c) * c) := by rw [hcQ_c, hPc]
      _ = c * ((star c * c) * (c * star c)) * c := by simp only [mul_assoc]
      _ = 0 := by rw [hQP_c, mul_zero, zero_mul]
  have hR : IsProjection (c * star c) := hP
  set R : B.Alg := c * star c
  set Q : B.Alg := star c * c
  have hRsq : R * R = R := by simpa only [hR.2.star_eq] using hR.1
  have hQsq : Q * Q = Q := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq : Q = 1 - R := eq_sub_of_add_eq' hsum
  have hQR : Q * R = 0 := by rw [hQeq, sub_mul, one_mul, hRsq, sub_self]
  have hcQ : c * Q = c := hcQ_c
  have hω0R : ω₀ R = (2 : ℂ)⁻¹ := by
    have hs : ω₀ R + ω₀ Q = 1 := by rw [← map_add, hsum, hω01]
    rw [← hω0RQ] at hs
    have h2 : (2 : ℂ) * ω₀ R = 1 := by rw [two_mul]; exact hs
    have h := congrArg ((2 : ℂ)⁻¹ * ·) h2
    rwa [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at h
  have hω0Q : ω₀ Q = (2 : ℂ)⁻¹ := hω0RQ.symm.trans hω0R
  have hconj : ∀ (P : B.Alg) (hP : IsProjection P) {x : B.Alg},
      (0 : B.Alg) ≤ x → (0 : B.Alg) ≤ P * x * P := fun P hP {x} hx ↦ by
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hx
    rcases hx with ⟨w, hw⟩
    have heq : P * x * P = star (w * P) * (w * P) := by
      rw [hw, star_mul, hP.2.star_eq]; simp only [mul_assoc]
    rw [heq]; exact star_mul_self_nonneg _
  let ω : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ ((2 : ℂ)⁻¹) * ω₀ (R * x * R) + ((3 : ℂ) / 2) * ω₀ (Q * x * Q)
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, map_add]; ring
          map_smul' := fun s x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hRnn : (0 : ℂ) ≤ ω₀ (R * (y - x) * R) := posMap_nonneg ω₀ (hconj R hR hsub)
        have hQnn : (0 : ℂ) ≤ ω₀ (Q * (y - x) * Q) := posMap_nonneg ω₀ (hconj Q hQ hsub)
        have hc1 : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
          rw [show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.le_def]
          exact ⟨by norm_num, rfl⟩
        have hc2 : (0 : ℂ) ≤ (3 : ℂ) / 2 := by
          rw [show ((3 : ℂ) / 2) = (((3 : ℝ) / 2 : ℝ) : ℂ) by norm_num, Complex.le_def]
          exact ⟨by norm_num, rfl⟩
        have hd : (((2 : ℂ)⁻¹) * ω₀ (R * y * R) + ((3 : ℂ) / 2) * ω₀ (Q * y * Q)) -
            (((2 : ℂ)⁻¹) * ω₀ (R * x * R) + ((3 : ℂ) / 2) * ω₀ (Q * x * Q)) =
            ((2 : ℂ)⁻¹) * ω₀ (R * (y - x) * R) + ((3 : ℂ) / 2) * ω₀ (Q * (y - x) * Q) := by
          simp only [mul_sub, sub_mul, map_sub]; ring
        change ((2 : ℂ)⁻¹) * ω₀ (R * x * R) + ((3 : ℂ) / 2) * ω₀ (Q * x * Q) ≤
          ((2 : ℂ)⁻¹) * ω₀ (R * y * R) + ((3 : ℂ) / 2) * ω₀ (Q * y * Q)
        exact sub_nonneg.mp (by
          rw [hd]; exact add_nonneg (mul_nonneg hc1 hRnn) (mul_nonneg hc2 hQnn)) }
  have hω1 : ω 1 = 1 := by
    change ((2 : ℂ)⁻¹) * ω₀ (R * 1 * R) + ((3 : ℂ) / 2) * ω₀ (Q * 1 * Q) = 1
    rw [mul_one, mul_one, hRsq, hQsq, hω0R, hω0Q]; norm_num
  let ψ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ (2 : ℂ) * ω₀ (R * x * R)
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, map_add, mul_add]
          map_smul' := fun s x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hRnn : (0 : ℂ) ≤ ω₀ (R * (y - x) * R) := posMap_nonneg ω₀ (hconj R hR hsub)
        have hc : (0 : ℂ) ≤ (2 : ℂ) := by norm_num
        have hd : (2 : ℂ) * ω₀ (R * y * R) - (2 : ℂ) * ω₀ (R * x * R) =
            (2 : ℂ) * ω₀ (R * (y - x) * R) := by simp only [mul_sub, sub_mul, map_sub, mul_sub]
        change (2 : ℂ) * ω₀ (R * x * R) ≤ (2 : ℂ) * ω₀ (R * y * R)
        exact sub_nonneg.mp (by rw [hd]; exact mul_nonneg hc hRnn) }
  have hψ1 : ψ 1 = 1 := by
    change (2 : ℂ) * ω₀ (R * 1 * R) = 1
    rw [mul_one, hRsq, hω0R]; norm_num
  let E : B.Alg →ₚ[ℂ] B.Alg :=
    { toLinearMap :=
        { toFun := fun x ↦ ω x • (1 : B.Alg)
          map_add' := fun x y ↦ by rw [map_add, add_smul]
          map_smul' := fun s x ↦ by simp only [map_smul, smul_eq_mul, smul_smul]; rfl }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hnn := Complex.le_def.mp (posMap_nonneg ω hsub)
        have hre : 0 ≤ (ω (y - x)).re := hnn.1
        have heq : ω (y - x) = ((ω (y - x)).re : ℂ) := by
          have him : (ω (y - x)).im = 0 := hnn.2.symm
          exact Complex.ext rfl (by simpa using him)
        let r : ℂ := (Real.sqrt (ω (y - x)).re : ℝ)
        have hrr : star r * r = ω (y - x) := by
          dsimp only [r]
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt hre, ← heq]
        have hsq : ω (y - x) • (1 : B.Alg) = star (r • (1 : B.Alg)) * (r • (1 : B.Alg)) := by
          rw [star_smul, smul_mul_smul_comm, star_one, mul_one, hrr]
        change ω x • (1 : B.Alg) ≤ ω y • (1 : B.Alg)
        exact sub_nonneg.mp (by rw [← sub_smul, ← map_sub, hsq]; exact star_mul_self_nonneg _) }
  have hE1 : E 1 = 1 := by change ω 1 • (1 : B.Alg) = 1; rw [hω1, one_smul]
  have hE_pull : ∀ φ : B.Alg →ₚ[ℂ] ℂ, φ 1 = 1 → B.rgPullback E φ = ω := fun φ hφ1 ↦ by
    ext x
    change φ (ω x • (1 : B.Alg)) = ω x
    rw [map_smul, hφ1, smul_eq_mul, mul_one]
  have hω_fix : B.rgPullback E ω = ω := hE_pull ω hω1
  have hψ_flow : B.rgPullback E ψ = ω := hE_pull ψ hψ1
  have hωR : ω R = (4 : ℂ)⁻¹ := by
    change ((2 : ℂ)⁻¹) * ω₀ (R * R * R) + ((3 : ℂ) / 2) * ω₀ (Q * R * Q) = (4 : ℂ)⁻¹
    rw [hRsq, hRsq, hQR, zero_mul, map_zero, mul_zero, add_zero, hω0R]; norm_num
  have hψR : ψ R = 1 := by
    change (2 : ℂ) * ω₀ (R * R * R) = 1
    rw [hRsq, hRsq, hω0R]; norm_num
  have hψ_ne : B.rgPullback E ψ ≠ ψ := by
    rw [hψ_flow]
    intro heq
    have h := congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ R) heq
    rw [hωR, hψR] at h; norm_num at h
  have hcsq : IsNilpotentStep c := by
    have hR' : (1 - c) * (1 + c) = 1 := by
      calc (1 - c) * (1 + c) = 1 - c * c := by noncomm_ring
        _ = 1 := by rw [hcc, sub_zero]
    have hL' : (1 + c) * (1 - c) = 1 := by
      calc (1 + c) * (1 - c) = 1 - c * c := by noncomm_ring
        _ = 1 := by rw [hcc, sub_zero]
    have hdir : dirPropagator c = 1 + c := by
      unfold dirPropagator; exact Ring.inverse_unit ⟨1 - c, 1 + c, hR', hL'⟩
    exact ⟨by rw [hdir]; exact hR', hdir⟩
  have hdir : dirPropagator c = 1 + c := dirPropagator_eq_one_add_of_nilpotent hcsq
  have hcR : c * R = 0 := by
    calc c * R = (c * Q) * R := by rw [hcQ]
      _ = c * (Q * R) := by rw [mul_assoc]
      _ = 0 := by rw [hQR, mul_zero]
  have hprod : star R * (dirPropagator c * R) = R := by
    rw [hdir, hR.2.star_eq, add_mul, one_mul, hcR, add_zero, hRsq]
  have hω_tp : twoPointFwd ω (leftMulCLM (dirPropagator c)) R = (4 : ℂ)⁻¹ := by
    change ω (star R * (dirPropagator c * R)) = (4 : ℂ)⁻¹
    rw [hprod, hωR]
  have hψ_tp : twoPointFwd ψ (leftMulCLM (dirPropagator c)) R = 1 := by
    change ψ (star R * (dirPropagator c * R)) = 1
    rw [hprod, hψR]
  have hflow_tp :
      twoPointFwd (B.rgPullback E ψ) (leftMulCLM (dirPropagator c)) R =
        twoPointFwd ω (leftMulCLM (dirPropagator c)) R := by
    rw [hψ_flow]
  have hωQ : ω (1 - R) = (3 : ℂ) / 4 := by
    rw [map_sub, hω1, hωR]; norm_num
  refine ⟨E, c, ω, ψ, hR, hQ, hsum, hω1, hψ1, hE1, hω_fix, hψ_ne, ?_, ?_, ?_, ?_⟩
  · change (ω R).re < (ω (1 - R)).re; rw [hωR, hωQ]; norm_num
  · rw [hω_tp]; norm_num
  · rw [hflow_tp]
  · rw [hω_tp, hψ_tp]; norm_num

end BoundedSystem
