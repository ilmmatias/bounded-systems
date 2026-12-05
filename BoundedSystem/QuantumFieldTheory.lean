module

public import BoundedSystem.QuantumMechanics
public import BoundedSystem.SpectralSymmetry
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
This module develops local algebraic dynamics, Pauli–Jordan lightcone vanishing, Schwinger–Dyson
equations, and Furry odd-correlator vanishing for any `BoundedSystem`:

- Localized unitary conjugation (`unitary_conj_mem_localizedSubalgebra`,
  `unitary_conj_eq_of_orthogonal_proj`, `unitary_conj_comm_of_orthogonal_proj`).
- Backward and Pauli–Jordan causal propagator vanishing between mutually uncoupled projections for
  square-zero transitions (`proj_mul_bwdPropagator_eq_zero_of_uncoupled`,
  `proj_mul_causalPropagator_eq_zero_of_mutually_uncoupled`,
  `corner_mul_causalPropagator_eq_zero_of_mutually_uncoupled`).
- Two-point forward correlator `twoPointFwd`, left and right Schwinger–Dyson equations, scale-shift
  covariance, and Furry three-point vanishing (`posMap_three_point_eq_zero_of_aut_odd`).
- Witnesses on every `BoundedSystem` (`exists_odd_aut_furry_witness`,
  `exists_dir_critical_susceptibility_bound`, `exists_local_net_dynamics`,
  `exists_schwinger_dyson_witness`, `exists_pauli_jordan_lightcone`,
  `exists_rg_running_twoPointFwd_witness`).
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

universe u

section GeneralLocalAlgebraicDynamics

variable {B : BoundedSystem.{u}}

/-- Conjugation by any unitary localized on `P` leaves `localizedSubalgebra P hP` invariant. -/
theorem unitary_conj_mem_localizedSubalgebra {P U X : B.Alg} (hP : IsProjection P)
    (hU : U ∈ localizedSubalgebra P hP) (hX : X ∈ localizedSubalgebra P hP) :
    U * X * star U ∈ localizedSubalgebra P hP :=
  mul_mem (mul_mem hU hX) (star_mem hU)

/-- Conjugation by a unitary localized on `Q` fixes every element localized on an orthogonal
projection `P` (`P * Q = 0`). -/
theorem unitary_conj_eq_of_orthogonal_proj {P Q U X : B.Alg} (hP : IsProjection P)
    (hQ : IsProjection Q) (horth : P * Q = 0) (hU2 : U * star U = 1)
    (hU : U ∈ localizedSubalgebra Q hQ) (hX : X ∈ localizedSubalgebra P hP) :
    U * X * star U = X := by
  have hcomm : U * X = X * U := localizedSubalgebra_subset_algComplement hP hQ horth hX U hU
  rw [hcomm, mul_assoc, hU2, mul_one]

/-- Unitary conjugations generated inside orthogonal localized subalgebras (`P * Q = 0`) commute. -/
theorem unitary_conj_comm_of_orthogonal_proj {P Q U₁ U₂ : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (horth : P * Q = 0)
    (hU₁ : U₁ ∈ localizedSubalgebra P hP) (hU₂ : U₂ ∈ localizedSubalgebra Q hQ) (X : B.Alg) :
    U₁ * (U₂ * X * star U₂) * star U₁ = U₂ * (U₁ * X * star U₁) * star U₂ := by
  have hc1 : U₂ * U₁ = U₁ * U₂ := localizedSubalgebra_subset_algComplement hP hQ horth hU₁ U₂ hU₂
  have hc2 : star U₂ * star U₁ = star U₁ * star U₂ :=
    localizedSubalgebra_subset_algComplement hP hQ horth (star_mem hU₁) (star U₂) (star_mem hU₂)
  calc U₁ * (U₂ * X * star U₂) * star U₁
      = (U₁ * U₂) * X * (star U₂ * star U₁) := by simp only [mul_assoc]
    _ = (U₂ * U₁) * X * (star U₁ * star U₂) := by rw [← hc1, hc2]
    _ = U₂ * (U₁ * X * star U₁) * star U₂ := by simp only [mul_assoc]

/-- Vanishing of the backward propagator between projections uncoupled in reverse. -/
theorem proj_mul_bwdPropagator_eq_zero_of_uncoupled (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) {P Q c : B.Alg}
    (hP : IsProjection P) (hQ : IsProjection Q) (horth : Q * P = 0) (hΦ : Φ c = star c)
    (hsq : c * c = 0) (hnc : Q * c * P = 0) :
    P * bwdPropagator Φ c * Q = 0 := by
  have hst : bwdPropagator Φ c = star (dirPropagator c) :=
    (star_dirPropagator_of_aut_eq_star hΦ).symm
  have h0 := proj_mul_dirPropagator_eq_zero_of_uncoupled horth hsq hnc
  have hstar := congrArg star h0
  rw [star_mul, star_mul, hP.2.star_eq, hQ.2.star_eq, star_zero, ← mul_assoc] at hstar
  rwa [hst]

/-- Pauli–Jordan causal propagator vanishing between mutually uncoupled projections. -/
theorem proj_mul_causalPropagator_eq_zero_of_mutually_uncoupled (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    {P Q c : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hPQ0 : P * Q = 0) (hQP0 : Q * P = 0) (hΦ : Φ c = star c) (hsq : c * c = 0)
    (hPQ : P * c * Q = 0) (hQP : Q * c * P = 0) :
    P * causalPropagator Φ c * Q = 0 := by
  rw [causalPropagator, mul_sub, sub_mul,
    proj_mul_dirPropagator_eq_zero_of_uncoupled hPQ0 hsq hPQ,
    proj_mul_bwdPropagator_eq_zero_of_uncoupled Φ hP hQ hQP0 hΦ hsq hQP, sub_self]

/-- Pauli–Jordan vanishing for corner elements on mutually uncoupled projections. -/
theorem corner_mul_causalPropagator_eq_zero_of_mutually_uncoupled (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg)
    {P Q c : B.Alg} (hP : IsProjection P) (hQ : IsProjection Q)
    (hPQ0 : P * Q = 0) (hQP0 : Q * P = 0) (hΦ : Φ c = star c) (hsq : c * c = 0)
    (hPQ : P * c * Q = 0) (hQP : Q * c * P = 0) (x y : B.Alg) :
    (P * x * P) * causalPropagator Φ c * (Q * y * Q) = 0 := by
  have h0 := proj_mul_causalPropagator_eq_zero_of_mutually_uncoupled Φ hP hQ hPQ0 hQP0 hΦ hsq hPQ
    hQP
  calc (P * x * P) * causalPropagator Φ c * (Q * y * Q)
      = (P * x) * (P * causalPropagator Φ c * Q) * (y * Q) := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

end GeneralLocalAlgebraicDynamics

section GeneralQFTStates

variable {B : BoundedSystem.{u}}

/-- Two-point forward correlation function `ω (X * dirPropagator f * Y)`. -/
noncomputable def twoPointFwd (ω : B.Alg →ₚ[ℂ] ℂ) (f X Y : B.Alg) : ℂ :=
  ω (X * dirPropagator f * Y)

theorem twoPointFwd_zero (ω : B.Alg →ₚ[ℂ] ℂ) (X Y : B.Alg) :
    twoPointFwd ω (0 : B.Alg) X Y = ω (X * Y) := by
  rw [twoPointFwd, dirPropagator_zero, mul_one]

/-- Left Schwinger–Dyson equation for `twoPointFwd ω` whenever `1 - f` is two-sided invertible. -/
theorem twoPointFwd_schwinger_dyson_left (ω : B.Alg →ₚ[ℂ] ℂ) {f g : B.Alg}
    (hL : (1 - f) * g = 1) (hR : g * (1 - f) = 1) (X Y : B.Alg) :
    twoPointFwd ω f X Y = ω (X * Y) + twoPointFwd ω f (X * f) Y := by
  unfold twoPointFwd
  conv_lhs => rw [dirPropagator_dyson_left hL hR]
  rw [mul_add, add_mul, mul_one, map_add]
  simp only [mul_assoc]

/-- Right Schwinger–Dyson equation for `twoPointFwd ω` whenever `1 - f` is two-sided invertible. -/
theorem twoPointFwd_schwinger_dyson_right (ω : B.Alg →ₚ[ℂ] ℂ) {f g : B.Alg}
    (hL : (1 - f) * g = 1) (hR : g * (1 - f) = 1) (X Y : B.Alg) :
    twoPointFwd ω f X Y = ω (X * Y) + twoPointFwd ω f X (f * Y) := by
  unfold twoPointFwd
  conv_lhs => rw [dirPropagator_dyson_right hL hR]
  rw [mul_add, add_mul, mul_one, map_add]
  simp only [mul_assoc]

/-- If `c * c = 0` and `ω c = 0`, then `ω (dirPropagator c) = 1`. -/
theorem posMap_dirPropagator_eq_one_of_vanish {ω : B.Alg →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {c : B.Alg}
    (hsq : c * c = 0) (hc0 : ω c = 0) :
    ω (dirPropagator c) = 1 := by
  rw [dirPropagator_eq_one_add_of_sq_eq_zero hsq, map_add, h1, hc0, add_zero]

/-- Furry vanishing for three-point correlators of elements odd under a `ω`-preserving `*-algebra`
automorphism. -/
theorem posMap_three_point_eq_zero_of_aut_odd {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) {x y z : B.Alg}
    (hx : Φ x = -x) (hy : Φ y = -y) (hz : Φ z = -z) :
    ω (x * y * z) = 0 := by
  apply posMap_eq_zero_of_aut_odd hinv
  rw [map_mul, map_mul, hx, hy, hz]
  simp only [neg_mul, mul_neg, neg_neg]

/-- The directed propagator `dirPropagator` is covariant under `scaleShift s₁ s₂`. -/
theorem dirPropagator_scaleShift {s₁ s₂ f g : B.Alg} (h1 : star s₁ * s₁ = 1)
    (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hL : (1 - f) * g = 1) (hR : g * (1 - f) = 1) :
    dirPropagator (scaleShift s₁ s₂ f) = scaleShift s₁ s₂ (dirPropagator f) := by
  have hLs : (1 - scaleShift s₁ s₂ f) * scaleShift s₁ s₂ g = 1 := by
    rw [← scaleShift_one hsum, ← scaleShift_sub, ← scaleShift_mul h1 h2 hsum, hL,
      scaleShift_one hsum]
  have hRs : scaleShift s₁ s₂ g * (1 - scaleShift s₁ s₂ f) = 1 := by
    rw [← scaleShift_one hsum, ← scaleShift_sub, ← scaleShift_mul h1 h2 hsum, hR,
      scaleShift_one hsum]
  rw [dirPropagator_eq_of_inv hLs hRs, dirPropagator_eq_of_inv hL hR]

/-- Scale-refinement invariance of the forward two-point function `twoPointFwd ω` in any
`scaleShift`-invariant state `ω`. -/
theorem twoPointFwd_scaleShift_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {s₁ s₂ f g : B.Alg}
    (h1 : star s₁ * s₁ = 1) (h2 : star s₂ * s₂ = 1) (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (hinv : ∀ x : B.Alg, ω (scaleShift s₁ s₂ x) = ω x)
    (hL : (1 - f) * g = 1) (hR : g * (1 - f) = 1) (X Y : B.Alg) :
    twoPointFwd ω (scaleShift s₁ s₂ f) (scaleShift s₁ s₂ X) (scaleShift s₁ s₂ Y) =
      twoPointFwd ω f X Y := by
  unfold twoPointFwd
  rw [dirPropagator_scaleShift h1 h2 hsum hL hR, ← scaleShift_mul h1 h2 hsum,
    ← scaleShift_mul h1 h2 hsum, hinv]

/-- Reference-scaled two-point forward correlator `ω (X * resolventPropagator u f * Y)`. -/
noncomputable def relTwoPointFwd (ω : B.Alg →ₚ[ℂ] ℂ) (u f X Y : B.Alg) : ℂ :=
  ω (X * resolventPropagator u f * Y)

theorem relTwoPointFwd_one (ω : B.Alg →ₚ[ℂ] ℂ) (f X Y : B.Alg) :
    relTwoPointFwd ω 1 f X Y = twoPointFwd ω f X Y := by
  rw [relTwoPointFwd, twoPointFwd, resolventPropagator_one]

theorem relTwoPointFwd_schwinger_dyson (ω : B.Alg →ₚ[ℂ] ℂ) {u v f g : B.Alg}
    (hvu : v * u = 1) (hL : (u - f) * g = 1) (hR : g * (u - f) = 1) (X Y : B.Alg) :
    relTwoPointFwd ω u f X Y =
      ω (X * v * Y) + ω (X * (v * f * resolventPropagator u f) * Y) := by
  conv_lhs => rw [relTwoPointFwd, resolventPropagator_schwinger_dyson_left hvu hL hR]
  rw [mul_add, add_mul, map_add]

theorem relTwoPointFwd_aut_of_invariant {ω : B.Alg →ₚ[ℂ] ℂ} {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg}
    (hinv : ∀ x : B.Alg, ω (Φ x) = ω x) (u f X Y : B.Alg) :
    relTwoPointFwd ω (Φ u) (Φ f) (Φ X) (Φ Y) = relTwoPointFwd ω u f X Y := by
  unfold relTwoPointFwd
  rw [← resolventPropagator_starAlgEquiv Φ u f, ← map_mul, ← map_mul, hinv]

end GeneralQFTStates

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- `B` admits a normalized state `ω`, a `ω`-preserving involution automorphism `Φ`, and a nonzero
self-adjoint `Φ`-odd element `Z` with vanishing one-point and three-point correlators. -/
theorem exists_odd_aut_furry_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (Z : B.Alg),
      ω 1 = 1 ∧ (∀ x : B.Alg, ω (Φ x) = ω x) ∧ IsSelfAdjoint Z ∧ Z ≠ 0 ∧ Φ Z = -Z ∧
      ω Z = 0 ∧ ω (Z * Z * Z) = 0 := by
  rcases B.exists_pauli_triple with
    ⟨ω, flipAut, _, _, _, Z, hω1, hωflip, _, _, _, _, _, _, hZ, _, _, hZsq, _, _, _, _, _, _,
      hflipZ, _⟩
  have hZne : Z ≠ 0 := by intro h0; rw [h0, zero_mul] at hZsq; exact zero_ne_one hZsq
  exact ⟨ω, flipAut, Z, hω1, hωflip, hZ, hZne, hflipZ,
    posMap_eq_zero_of_aut_odd hωflip hflipZ,
    posMap_three_point_eq_zero_of_aut_odd hωflip hflipZ hflipZ hflipZ⟩

/-- `B` admits a nonzero square-zero directed transition `f ∈ B.dirOf s₁ s₂` with positive causal
dispersion `0 < causalDecay f` and finite propagator norm bound `‖dirPropagator f‖ ≤ 1 + ‖f‖`. -/
theorem exists_dir_critical_susceptibility_bound :
    ∃ s₁ s₂ f : B.Alg,
      f ∈ B.dirOf s₁ s₂ ∧ f ≠ 0 ∧ f * f = 0 ∧ 0 < causalDecay f ∧
      ‖dirPropagator f‖ ≤ 1 + ‖f‖ := by
  rcases B.exists_square_zero_in_dir with ⟨s₁, s₂, f, hf_dir, hf_ne, hsq⟩
  exact ⟨s₁, s₂, f, hf_dir, hf_ne, hsq, causalDecay_pos_of_sq_eq_zero hf_ne hsq,
    norm_dirPropagator_le_of_sq_eq_zero hsq⟩

/-- `B` admits a complementary local net (`P` and `1 - P`) carrying commuting localized unitaries
`U₁, U₂` acting nontrivially on their respective regions, where `U₁` preserves
`localizedSubalgebra P hP` and `U₂` fixes it. -/
theorem exists_local_net_dynamics :
    ∃ (P : B.Alg) (hP : IsProjection P) (U₁ U₂ X₁ X₂ : B.Alg),
      U₁ ∈ localizedSubalgebra P hP ∧
      U₂ ∈ localizedSubalgebra (1 - P) hP.complement ∧
      X₁ ∈ localizedSubalgebra P hP ∧
      U₁ * X₁ * star U₁ ≠ X₁ ∧
      X₂ ∈ localizedSubalgebra (1 - P) hP.complement ∧
      U₂ * X₂ * star U₂ ≠ X₂ ∧
      star U₁ * U₁ = 1 ∧ U₁ * star U₁ = 1 ∧
      star U₂ * U₂ = 1 ∧ U₂ * star U₂ = 1 ∧
      (∀ X ∈ localizedSubalgebra P hP,
        U₁ * X * star U₁ ∈ localizedSubalgebra P hP ∧
        U₂ * X * star U₂ = X) ∧
      (∀ X : B.Alg, U₁ * (U₂ * X * star U₂) * star U₁ = U₂ * (U₁ * X * star U₁) * star U₂) := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, _⟩
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by have h := congrArg star h12; simpa [star_mul] using h
  let P : B.Alg := s₁ * star s₁
  have hP : IsProjection P :=
    ⟨by dsimp only [P]; rw [mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have h1mP : 1 - P = s₂ * star s₂ := by dsimp only [P]; exact (eq_sub_of_add_eq' hsum).symm
  let w₁ : B.Alg := s₁ * s₁; let w₂ : B.Alg := s₁ * s₂
  let v₁ : B.Alg := s₂ * s₁; let v₂ : B.Alg := s₂ * s₂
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
  have hv1 : star v₁ * v₁ = 1 := by
    calc star (s₂ * s₁) * (s₂ * s₁) = star s₁ * (star s₂ * s₂) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h2, mul_one, h1]
  have hv2 : star v₂ * v₂ = 1 := by
    calc star (s₂ * s₂) * (s₂ * s₂) = star s₂ * (star s₂ * s₂) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h2, mul_one, h2]
  have hv12 : star v₁ * v₂ = 0 := by
    calc star (s₂ * s₁) * (s₂ * s₂) = star s₁ * (star s₂ * s₂) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h2, mul_one, h12]
  have hv21 : star v₂ * v₁ = 0 := by have h := congrArg star hv12; simpa [star_mul] using h
  let S₁ : B.Alg := w₁ * star w₂ + w₂ * star w₁
  let S₂ : B.Alg := v₁ * star v₂ + v₂ * star v₁
  let U₁ : B.Alg := (1 - P) + S₁
  let U₂ : B.Alg := P + S₂
  let X₁ : B.Alg := w₁ * star w₁
  have hS1_sa : star S₁ = S₁ := by
    dsimp only [S₁]; simp only [star_add, star_mul, star_star, add_comm]
  have hS2_sa : star S₂ = S₂ := by
    dsimp only [S₂]; simp only [star_add, star_mul, star_star, add_comm]
  have hS1_sq : S₁ * S₁ = P := by
    dsimp only [S₁]
    rw [add_mul, mul_add, mul_add]
    have t1 : (w₁ * star w₂) * (w₁ * star w₂) = 0 := by
      calc (w₁ * star w₂) * (w₁ * star w₂) = w₁ * (star w₂ * w₁) * star w₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hw21, mul_zero, zero_mul]
    have t2 : (w₁ * star w₂) * (w₂ * star w₁) = w₁ * star w₁ := by
      calc (w₁ * star w₂) * (w₂ * star w₁) = w₁ * (star w₂ * w₂) * star w₁ := by
            simp only [mul_assoc]
        _ = w₁ * star w₁ := by rw [hw2, mul_one]
    have t3 : (w₂ * star w₁) * (w₁ * star w₂) = w₂ * star w₂ := by
      calc (w₂ * star w₁) * (w₁ * star w₂) = w₂ * (star w₁ * w₁) * star w₂ := by
            simp only [mul_assoc]
        _ = w₂ * star w₂ := by rw [hw1, mul_one]
    have t4 : (w₂ * star w₁) * (w₂ * star w₁) = 0 := by
      calc (w₂ * star w₁) * (w₂ * star w₁) = w₂ * (star w₁ * w₂) * star w₁ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hw12, mul_zero, zero_mul]
    rw [t1, t2, t3, t4, zero_add, add_zero]
    calc (s₁ * s₁) * star (s₁ * s₁) + (s₁ * s₂) * star (s₁ * s₂)
        = s₁ * (s₁ * star s₁ + s₂ * star s₂) * star s₁ := by
          simp only [star_mul, mul_add, add_mul, mul_assoc]
      _ = P := by rw [hsum, mul_one]
  have hS2_sq : S₂ * S₂ = 1 - P := by
    dsimp only [S₂]
    rw [add_mul, mul_add, mul_add]
    have t1 : (v₁ * star v₂) * (v₁ * star v₂) = 0 := by
      calc (v₁ * star v₂) * (v₁ * star v₂) = v₁ * (star v₂ * v₁) * star v₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hv21, mul_zero, zero_mul]
    have t2 : (v₁ * star v₂) * (v₂ * star v₁) = v₁ * star v₁ := by
      calc (v₁ * star v₂) * (v₂ * star v₁) = v₁ * (star v₂ * v₂) * star v₁ := by
            simp only [mul_assoc]
        _ = v₁ * star v₁ := by rw [hv2, mul_one]
    have t3 : (v₂ * star v₁) * (v₁ * star v₂) = v₂ * star v₂ := by
      calc (v₂ * star v₁) * (v₁ * star v₂) = v₂ * (star v₁ * v₁) * star v₂ := by
            simp only [mul_assoc]
        _ = v₂ * star v₂ := by rw [hv1, mul_one]
    have t4 : (v₂ * star v₁) * (v₂ * star v₁) = 0 := by
      calc (v₂ * star v₁) * (v₂ * star v₁) = v₂ * (star v₁ * v₂) * star v₁ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hv12, mul_zero, zero_mul]
    rw [t1, t2, t3, t4, zero_add, add_zero, h1mP]
    calc (s₂ * s₁) * star (s₂ * s₁) + (s₂ * s₂) * star (s₂ * s₂)
        = s₂ * (s₁ * star s₁ + s₂ * star s₂) * star s₂ := by
          simp only [star_mul, mul_add, add_mul, mul_assoc]
      _ = s₂ * star s₂ := by rw [hsum, mul_one]
  have hPS1 : P * S₁ * P = S₁ := by
    have hL : ∀ a : B.Alg, P * (s₁ * a) = s₁ * a := fun a ↦ by
      calc (s₁ * star s₁) * (s₁ * a) = s₁ * (star s₁ * s₁) * a := by simp only [mul_assoc]
        _ = s₁ * a := by rw [h1, mul_one]
    have hR : ∀ a : B.Alg, star (s₁ * a) * P = star (s₁ * a) := fun a ↦ by
      calc star (s₁ * a) * (s₁ * star s₁) = star a * (star s₁ * s₁) * star s₁ := by
            simp only [star_mul, mul_assoc]
        _ = star (s₁ * a) := by rw [h1, mul_one, star_mul]
    dsimp only [S₁, w₁, w₂]; rw [mul_add, add_mul]
    calc P * (s₁ * s₁ * star (s₁ * s₂)) * P + P * (s₁ * s₂ * star (s₁ * s₁)) * P
        = (P * (s₁ * s₁)) * (star (s₁ * s₂) * P) + (P * (s₁ * s₂)) * (star (s₁ * s₁) * P) := by
          simp only [mul_assoc]
      _ = s₁ * s₁ * star (s₁ * s₂) + s₁ * s₂ * star (s₁ * s₁) := by rw [hL, hL, hR, hR]
  have hQS2 : (1 - P) * S₂ * (1 - P) = S₂ := by
    rw [h1mP]
    have hL : ∀ a : B.Alg, (s₂ * star s₂) * (s₂ * a) = s₂ * a := fun a ↦ by
      calc (s₂ * star s₂) * (s₂ * a) = s₂ * (star s₂ * s₂) * a := by simp only [mul_assoc]
        _ = s₂ * a := by rw [h2, mul_one]
    have hR : ∀ a : B.Alg, star (s₂ * a) * (s₂ * star s₂) = star (s₂ * a) := fun a ↦ by
      calc star (s₂ * a) * (s₂ * star s₂) = star a * (star s₂ * s₂) * star s₂ := by
            simp only [star_mul, mul_assoc]
        _ = star (s₂ * a) := by rw [h2, mul_one, star_mul]
    dsimp only [S₂, v₁, v₂]; rw [mul_add, add_mul]
    calc (s₂ * star s₂) * (s₂ * s₁ * star (s₂ * s₂)) * (s₂ * star s₂) +
          (s₂ * star s₂) * (s₂ * s₂ * star (s₂ * s₁)) * (s₂ * star s₂)
        = ((s₂ * star s₂) * (s₂ * s₁)) * (star (s₂ * s₂) * (s₂ * star s₂)) +
          ((s₂ * star s₂) * (s₂ * s₂)) * (star (s₂ * s₁) * (s₂ * star s₂)) := by
          simp only [mul_assoc]
      _ = s₂ * s₁ * star (s₂ * s₂) + s₂ * s₂ * star (s₂ * s₁) := by rw [hL, hL, hR, hR]
  have hS1_mem : S₁ ∈ localizedSubalgebra P hP := by
    have h := corner_mem_localizedSubalgebra hP S₁; rwa [hPS1] at h
  have hS2_mem : S₂ ∈ localizedSubalgebra (1 - P) hP.complement := by
    have h := corner_mem_localizedSubalgebra hP.complement S₂; rwa [hQS2] at h
  have hU₁_mem : U₁ ∈ localizedSubalgebra P hP :=
    add_mem (sub_mem (one_mem _) (self_mem_localizedSubalgebra hP)) hS1_mem
  have hU₂_mem : U₂ ∈ localizedSubalgebra (1 - P) hP.complement := by
    have hP_mem : P ∈ localizedSubalgebra (1 - P) hP.complement := by
      simpa [sub_sub_cancel] using
        sub_mem (one_mem (localizedSubalgebra (1 - P) hP.complement))
          (self_mem_localizedSubalgebra hP.complement)
    exact add_mem hP_mem hS2_mem
  have hPX1P : P * X₁ * P = X₁ := by
    calc (s₁ * star s₁) * (s₁ * s₁ * star (s₁ * s₁)) * (s₁ * star s₁)
        = (s₁ * (star s₁ * s₁) * s₁) * (star s₁ * (star s₁ * s₁) * star s₁) := by
          simp only [star_mul, mul_assoc]
      _ = X₁ := by rw [h1, mul_one, mul_one]; simp only [X₁, w₁, star_mul, mul_assoc]
  have hX₁_mem : X₁ ∈ localizedSubalgebra P hP := by
    have h := corner_mem_localizedSubalgebra hP X₁; rwa [hPX1P] at h
  have h1mP_S1 : (1 - P) * S₁ = 0 := by
    rw [← hPS1]; calc (1 - P) * (P * S₁ * P) = ((1 - P) * P) * S₁ * P := by simp only [mul_assoc]
      _ = 0 := by rw [hP.complement_mul, zero_mul, zero_mul]
  have hS1_1mP : S₁ * (1 - P) = 0 := by
    rw [← hPS1]; calc (P * S₁ * P) * (1 - P) = P * S₁ * (P * (1 - P)) := by simp only [mul_assoc]
      _ = 0 := by rw [hP.mul_complement, mul_zero]
  have hP_S2 : P * S₂ = 0 := by
    rw [← hQS2]
    calc P * ((1 - P) * S₂ * (1 - P)) = (P * (1 - P)) * S₂ * (1 - P) := by simp only [mul_assoc]
      _ = 0 := by rw [hP.mul_complement, zero_mul, zero_mul]
  have hS2_P : S₂ * P = 0 := by
    rw [← hQS2]
    calc ((1 - P) * S₂ * (1 - P)) * P = (1 - P) * S₂ * ((1 - P) * P) := by simp only [mul_assoc]
      _ = 0 := by rw [hP.complement_mul, mul_zero]
  have hU₁_sa : star U₁ = U₁ := by
    dsimp only [U₁]; rw [star_add, hP.complement.2.star_eq, hS1_sa]
  have hU₂_sa : star U₂ = U₂ := by
    dsimp only [U₂]; rw [star_add, hP.2.star_eq, hS2_sa]
  have hU₁_sq : U₁ * U₁ = 1 := by
    dsimp only [U₁]
    rw [add_mul (1 - P) S₁, mul_add (1 - P), mul_add S₁, hP.complement.1, h1mP_S1, hS1_1mP,
      hS1_sq, add_zero, zero_add, sub_add_cancel]
  have hU₂_sq : U₂ * U₂ = 1 := by
    dsimp only [U₂]
    rw [add_mul P S₂, mul_add P, mul_add S₂, hP.1, hP_S2, hS2_P, hS2_sq, add_zero, zero_add,
      add_sub_cancel]
  have hU₁_nontriv : U₁ * X₁ * star U₁ ≠ X₁ := by
    rw [hU₁_sa]
    have h1mP_X1 : (1 - P) * X₁ = 0 := by
      rw [← hPX1P]
      calc (1 - P) * (P * X₁ * P) = ((1 - P) * P) * X₁ * P := by simp only [mul_assoc]
        _ = 0 := by rw [hP.complement_mul, zero_mul, zero_mul]
    have hX1_1mP : X₁ * (1 - P) = 0 := by
      rw [← hPX1P]
      calc (P * X₁ * P) * (1 - P) = P * X₁ * (P * (1 - P)) := by simp only [mul_assoc]
        _ = 0 := by rw [hP.mul_complement, mul_zero]
    have hconj : U₁ * X₁ * U₁ = w₂ * star w₂ := by
      dsimp only [U₁]
      rw [add_mul (1 - P) S₁ X₁, h1mP_X1, zero_add, mul_add (S₁ * X₁) (1 - P) S₁,
        mul_assoc S₁ X₁ (1 - P), hX1_1mP, mul_zero, zero_add]
      dsimp only [S₁, X₁]
      have hL : (w₁ * star w₂ + w₂ * star w₁) * (w₁ * star w₁) = w₂ * star w₁ := by
        rw [add_mul]
        have a1 : (w₁ * star w₂) * (w₁ * star w₁) = 0 := by
          calc (w₁ * star w₂) * (w₁ * star w₁) = w₁ * (star w₂ * w₁) * star w₁ := by
                simp only [mul_assoc]
            _ = 0 := by rw [hw21, mul_zero, zero_mul]
        have a2 : (w₂ * star w₁) * (w₁ * star w₁) = w₂ * star w₁ := by
          calc (w₂ * star w₁) * (w₁ * star w₁) = w₂ * (star w₁ * w₁) * star w₁ := by
                simp only [mul_assoc]
            _ = w₂ * star w₁ := by rw [hw1, mul_one]
        rw [a1, a2, zero_add]
      rw [hL, mul_add]
      have b1 : (w₂ * star w₁) * (w₁ * star w₂) = w₂ * star w₂ := by
        calc (w₂ * star w₁) * (w₁ * star w₂) = w₂ * (star w₁ * w₁) * star w₂ := by
              simp only [mul_assoc]
          _ = w₂ * star w₂ := by rw [hw1, mul_one]
      have b2 : (w₂ * star w₁) * (w₂ * star w₁) = 0 := by
        calc (w₂ * star w₁) * (w₂ * star w₁) = w₂ * (star w₁ * w₂) * star w₁ := by
              simp only [mul_assoc]
          _ = 0 := by rw [hw12, mul_zero, zero_mul]
      rw [b1, b2, add_zero]
    rw [hconj]
    intro heq
    have hm := congrArg (fun u : B.Alg ↦ star w₁ * u * w₁) heq
    have hl : star w₁ * (w₂ * star w₂) * w₁ = 0 := by
      calc star w₁ * (w₂ * star w₂) * w₁ = (star w₁ * w₂) * (star w₂ * w₁) := by
            simp only [mul_assoc]
        _ = 0 := by rw [hw12, zero_mul]
    have hr : star w₁ * X₁ * w₁ = 1 := by
      calc star w₁ * (w₁ * star w₁) * w₁ = (star w₁ * w₁) * (star w₁ * w₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [hw1, mul_one]
    rw [hl, hr] at hm; exact zero_ne_one hm
  let X₂ : B.Alg := v₁ * star v₁
  have hQX2Q : (1 - P) * X₂ * (1 - P) = X₂ := by
    dsimp only [X₂, v₁]; rw [h1mP]
    calc (s₂ * star s₂) * (s₂ * s₁ * star (s₂ * s₁)) * (s₂ * star s₂)
        = s₂ * (star s₂ * s₂) * s₁ * star s₁ * (star s₂ * s₂) * star s₂ := by
            simp only [star_mul, mul_assoc]
      _ = s₂ * s₁ * star (s₂ * s₁) := by rw [h2, mul_one, mul_one]; simp only [star_mul, mul_assoc]
  have hX₂_mem : X₂ ∈ localizedSubalgebra (1 - P) hP.complement := by
    rw [← hQX2Q]; exact corner_mem_localizedSubalgebra hP.complement X₂
  have hU₂_nontriv : U₂ * X₂ * star U₂ ≠ X₂ := by
    rw [hU₂_sa]
    have hPX2 : P * X₂ = 0 := by
      dsimp only [P, X₂, v₁]
      calc (s₁ * star s₁) * (s₂ * s₁ * star (s₂ * s₁))
          = s₁ * (star s₁ * s₂) * s₁ * star (s₂ * s₁) := by simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
    have hS2X2 : S₂ * X₂ = v₂ * star v₁ := by
      dsimp only [S₂, X₂]; rw [add_mul]
      have ha : (v₁ * star v₂) * (v₁ * star v₁) = 0 := by
        calc (v₁ * star v₂) * (v₁ * star v₁) = v₁ * (star v₂ * v₁) * star v₁ := by
              simp only [mul_assoc]
          _ = 0 := by rw [hv21, mul_zero, zero_mul]
      have hb : (v₂ * star v₁) * (v₁ * star v₁) = v₂ * star v₁ := by
        calc (v₂ * star v₁) * (v₁ * star v₁) = v₂ * (star v₁ * v₁) * star v₁ := by
              simp only [mul_assoc]
          _ = v₂ * star v₁ := by rw [hv1, mul_one]
      rw [ha, hb, zero_add]
    have hUX2 : U₂ * X₂ = v₂ * star v₁ := by
      dsimp only [U₂]; rw [add_mul, hPX2, hS2X2, zero_add]
    have hUX2U : U₂ * X₂ * U₂ = v₂ * star v₂ := by
      rw [hUX2]; dsimp only [U₂]; rw [mul_add]
      have ha : (v₂ * star v₁) * P = 0 := by
        dsimp only [P, v₁]
        calc v₂ * star (s₂ * s₁) * (s₁ * star s₁)
            = v₂ * star s₁ * (star s₂ * s₁) * star s₁ := by simp only [star_mul, mul_assoc]
          _ = 0 := by rw [h21, mul_zero, zero_mul]
      have hb : (v₂ * star v₁) * S₂ = v₂ * star v₂ := by
        dsimp only [S₂]; rw [mul_add]
        have h1' : (v₂ * star v₁) * (v₁ * star v₂) = v₂ * star v₂ := by
          calc (v₂ * star v₁) * (v₁ * star v₂) = v₂ * (star v₁ * v₁) * star v₂ := by
                simp only [mul_assoc]
            _ = v₂ * star v₂ := by rw [hv1, mul_one]
        have h2' : (v₂ * star v₁) * (v₂ * star v₁) = 0 := by
          calc (v₂ * star v₁) * (v₂ * star v₁) = v₂ * (star v₁ * v₂) * star v₁ := by
                simp only [mul_assoc]
            _ = 0 := by rw [hv12, mul_zero, zero_mul]
        rw [h1', h2', add_zero]
      rw [ha, hb, zero_add]
    rw [hUX2U]; intro heq
    have hm := congrArg (fun a : B.Alg ↦ star v₁ * a * v₁) heq
    have hl : star v₁ * (v₂ * star v₂) * v₁ = 0 := by
      calc star v₁ * (v₂ * star v₂) * v₁ = (star v₁ * v₂) * star v₂ * v₁ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hv12, zero_mul, zero_mul]
    have hr : star v₁ * (v₁ * star v₁) * v₁ = 1 := by
      calc star v₁ * (v₁ * star v₁) * v₁ = (star v₁ * v₁) * (star v₁ * v₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [hv1, mul_one]
    rw [hl, hr] at hm; exact zero_ne_one hm
  exact ⟨P, hP, U₁, U₂, X₁, X₂, hU₁_mem, hU₂_mem, hX₁_mem, hU₁_nontriv, hX₂_mem, hU₂_nontriv,
    by rw [hU₁_sa, hU₁_sq], by rw [hU₁_sa, hU₁_sq],
    by rw [hU₂_sa, hU₂_sq], by rw [hU₂_sa, hU₂_sq],
    fun X hX ↦ ⟨unitary_conj_mem_localizedSubalgebra hP hU₁_mem hX,
      unitary_conj_eq_of_orthogonal_proj hP hP.complement hP.mul_complement
        (by rw [hU₂_sa, hU₂_sq]) hU₂_mem hX⟩,
    fun X ↦ unitary_conj_comm_of_orthogonal_proj hP hP.complement hP.mul_complement
      hU₁_mem hU₂_mem X⟩

/-- `B` admits a normalized faithful state `ω`, a projection `P`, and a nonzero square-zero directed
transition `c ∈ B.dirOf s₁ s₂` satisfying the left and right Schwinger–Dyson equations with
`ω (dirPropagator c) = 1` and `twoPointFwd ω c (1 - P) P = 0`. -/
theorem exists_schwinger_dyson_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ P c : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ IsProjection P ∧
      c ∈ B.dirOf s₁ s₂ ∧ c ≠ 0 ∧ c * c = 0 ∧
      ω (dirPropagator c) = 1 ∧
      (∀ X Y : B.Alg, twoPointFwd ω c X Y = ω (X * Y) + twoPointFwd ω c (X * c) Y) ∧
      (∀ X Y : B.Alg, twoPointFwd ω c X Y = ω (X * Y) + twoPointFwd ω c X (c * Y)) ∧
      twoPointFwd ω c (1 - P) P = 0 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, _, _, hω1, hfaith, _, _, _, _, _, _, _, _, h1, h2, _, h21, hsum, _, _, _, hc_dir,
      _, _, _, _, _, hωc⟩
  let P : B.Alg := s₁ * star s₁
  let c : B.Alg := s₁ * star s₂
  have hP : IsProjection P :=
    ⟨by calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hcompl : 1 - P = s₂ * star s₂ := by
    change 1 - s₁ * star s₁ = s₂ * star s₂; rw [← hsum]; abel
  have hc_ne : c ≠ 0 := by
    intro h0
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
    simp only [c, mul_zero, zero_mul] at h
    have heq : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    rw [heq] at h; exact one_ne_zero h
  have hc_sq : c * c = 0 := by
    calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  rcases inv_one_sub_of_sq_eq_zero hc_sq with ⟨g, hL, hR⟩
  have hQcP : (1 - P) * c * P = 0 := by
    rw [hcompl]
    calc (s₂ * star s₂) * (s₁ * star s₂) * (s₁ * star s₁)
        = s₂ * (star s₂ * s₁) * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  refine ⟨ω, s₁, s₂, P, c, hω1, hfaith, hP, hc_dir, hc_ne, hc_sq,
    posMap_dirPropagator_eq_one_of_vanish hω1 hc_sq hωc,
    twoPointFwd_schwinger_dyson_left ω hL hR,
    twoPointFwd_schwinger_dyson_right ω hL hR, ?_⟩
  unfold twoPointFwd
  rw [proj_mul_dirPropagator_eq_zero_of_uncoupled hP.complement_mul hc_sq hQcP, map_zero]

/-- `B` admits a time-reversal involution `Φ`, a nonzero square-zero directed transition `c` with
`Φ c = star c`, a source projection `P`, a spacelike projection `Q_sp` where `causalPropagator Φ c`
vanishes on `(P * x * P, Q_sp * y * Q_sp)`, and a timelike projection `Q_tl` where
`P * causalPropagator Φ c * Q_tl ≠ 0`. -/
theorem exists_pauli_jordan_lightcone :
    ∃ (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P Q_sp Q_tl c : B.Alg),
      (∀ x : B.Alg, Φ (Φ x) = x) ∧
      IsProjection P ∧ IsProjection Q_sp ∧ IsProjection Q_tl ∧
      P * Q_sp = 0 ∧ Q_sp * P = 0 ∧ P * Q_tl = 0 ∧ Q_tl * P = 0 ∧
      c ≠ 0 ∧ Φ c = star c ∧ c * c = 0 ∧
      P * causalPropagator Φ c * Q_sp = 0 ∧
      (∀ x y : B.Alg, (P * x * P) * causalPropagator Φ c * (Q_sp * y * Q_sp) = 0) ∧
      P * causalPropagator Φ c * Q_tl ≠ 0 := by
  rcases B.exists_klein4_dir_splitting with
    ⟨s₁, s₂, flipAut, _, h1, h2, hsum, hflip, hflip2, hflip_inv, _, _, _, _, _, _, _, _⟩
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁ (star s₁), h1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, h2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by have h := congrArg star h12; simpa [star_mul] using h
  let w₁ : B.Alg := s₁ * s₁; let w₂ : B.Alg := s₁ * s₂; let w₄ : B.Alg := s₂ * s₂
  have hw1 : star w₁ * w₁ = 1 := by
    calc star (s₁ * s₁) * (s₁ * s₁) = star s₁ * (star s₁ * s₁) * s₁ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h1, mul_one, h1]
  have hw2 : star w₂ * w₂ = 1 := by
    calc star (s₁ * s₂) * (s₁ * s₂) = star s₂ * (star s₁ * s₁) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h1, mul_one, h2]
  have hw4 : star w₄ * w₄ = 1 := by
    calc star (s₂ * s₂) * (s₂ * s₂) = star s₂ * (star s₂ * s₂) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 1 := by rw [h2, mul_one, h2]
  have hw12 : star w₁ * w₂ = 0 := by
    calc star (s₁ * s₁) * (s₁ * s₂) = star s₁ * (star s₁ * s₁) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h1, mul_one, h12]
  have hw14 : star w₁ * w₄ = 0 := by
    calc star (s₁ * s₁) * (s₂ * s₂) = star s₁ * (star s₁ * s₂) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hw24 : star w₂ * w₄ = 0 := by
    calc star (s₁ * s₂) * (s₂ * s₂) = star s₂ * (star s₁ * s₂) * s₂ := by
          simp only [star_mul, mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hw21 : star w₂ * w₁ = 0 := by have h := congrArg star hw12; simpa [star_mul] using h
  have hw41 : star w₄ * w₁ = 0 := by have h := congrArg star hw14; simpa [star_mul] using h
  have hw42 : star w₄ * w₂ = 0 := by have h := congrArg star hw24; simpa [star_mul] using h
  let P : B.Alg := w₁ * star w₁
  let Q_sp : B.Alg := w₂ * star w₂
  let Q_tl : B.Alg := w₄ * star w₄
  let c : B.Alg := w₁ * star w₄
  have hP : IsProjection P :=
    ⟨by calc (w₁ * star w₁) * (w₁ * star w₁) = w₁ * (star w₁ * w₁) * star w₁ := by
              simp only [mul_assoc]
          _ = w₁ * star w₁ := by rw [hw1, mul_one],
     by change star (w₁ * star w₁) = w₁ * star w₁; rw [star_mul, star_star]⟩
  have hQsp : IsProjection Q_sp :=
    ⟨by calc (w₂ * star w₂) * (w₂ * star w₂) = w₂ * (star w₂ * w₂) * star w₂ := by
              simp only [mul_assoc]
          _ = w₂ * star w₂ := by rw [hw2, mul_one],
     by change star (w₂ * star w₂) = w₂ * star w₂; rw [star_mul, star_star]⟩
  have hQtl : IsProjection Q_tl :=
    ⟨by calc (w₄ * star w₄) * (w₄ * star w₄) = w₄ * (star w₄ * w₄) * star w₄ := by
              simp only [mul_assoc]
          _ = w₄ * star w₄ := by rw [hw4, mul_one],
     by change star (w₄ * star w₄) = w₄ * star w₄; rw [star_mul, star_star]⟩
  have hPQsp : P * Q_sp = 0 := by
    calc (w₁ * star w₁) * (w₂ * star w₂) = w₁ * (star w₁ * w₂) * star w₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hw12, mul_zero, zero_mul]
  have hQspP : Q_sp * P = 0 := by
    calc (w₂ * star w₂) * (w₁ * star w₁) = w₂ * (star w₂ * w₁) * star w₁ := by simp only [mul_assoc]
      _ = 0 := by rw [hw21, mul_zero, zero_mul]
  have hPQtl : P * Q_tl = 0 := by
    calc (w₁ * star w₁) * (w₄ * star w₄) = w₁ * (star w₁ * w₄) * star w₄ := by simp only [mul_assoc]
      _ = 0 := by rw [hw14, mul_zero, zero_mul]
  have hQtlP : Q_tl * P = 0 := by
    calc (w₄ * star w₄) * (w₁ * star w₁) = w₄ * (star w₄ * w₁) * star w₁ := by simp only [mul_assoc]
      _ = 0 := by rw [hw41, mul_zero, zero_mul]
  have hc_ne : c ≠ 0 := by
    intro h0
    have hm := congrArg (fun a : B.Alg ↦ star w₁ * a * w₄) h0
    have hl : star w₁ * (w₁ * star w₄) * w₄ = 1 := by
      calc star w₁ * (w₁ * star w₄) * w₄ = (star w₁ * w₁) * (star w₄ * w₄) := by
            simp only [mul_assoc]
        _ = 1 := by rw [hw1, hw4, mul_one]
    simp only [mul_zero, zero_mul] at hm; rw [hl] at hm; exact one_ne_zero hm
  have hc_flip : flipAut c = star c := by
    dsimp only [c, w₁, w₄]
    simp only [map_mul, map_star, hflip, hflip2, star_mul, star_star, mul_assoc]
  have hc_sq : c * c = 0 := by
    calc (w₁ * star w₄) * (w₁ * star w₄) = w₁ * (star w₄ * w₁) * star w₄ := by simp only [mul_assoc]
      _ = 0 := by rw [hw41, mul_zero, zero_mul]
  have hPcQsp : P * c * Q_sp = 0 := by
    calc (w₁ * star w₁) * (w₁ * star w₄) * (w₂ * star w₂)
        = w₁ * (star w₁ * w₁) * (star w₄ * w₂) * star w₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hw42, mul_zero, zero_mul]
  have hQspcP : Q_sp * c * P = 0 := by
    calc (w₂ * star w₂) * (w₁ * star w₄) * (w₁ * star w₁)
        = w₂ * (star w₂ * w₁) * star w₄ * (w₁ * star w₁) := by simp only [mul_assoc]
      _ = 0 := by rw [hw21, mul_zero, zero_mul, zero_mul]
  have hsp_zero : P * causalPropagator flipAut c * Q_sp = 0 :=
    proj_mul_causalPropagator_eq_zero_of_mutually_uncoupled flipAut hP hQsp hPQsp hQspP
      hc_flip hc_sq hPcQsp hQspcP
  have htl_eq : P * causalPropagator flipAut c * Q_tl = c := by
    have hdir : dirPropagator c = 1 + c := dirPropagator_eq_one_add_of_sq_eq_zero hc_sq
    have hbwd : bwdPropagator flipAut c = 1 + star c := by
      rw [bwdPropagator, hdir, map_add, map_one, hc_flip]
    rw [causalPropagator, hdir, hbwd, show (1 + c) - (1 + star c) = c - star c by abel,
      mul_sub, sub_mul]
    have ha : P * c * Q_tl = c := by
      calc (w₁ * star w₁) * (w₁ * star w₄) * (w₄ * star w₄)
          = w₁ * (star w₁ * w₁) * (star w₄ * w₄) * star w₄ := by simp only [mul_assoc]
        _ = w₁ * star w₄ := by rw [hw1, hw4, mul_one, mul_one]
    have hb : P * star c * Q_tl = 0 := by
      have hsc : star c = w₄ * star w₁ := by dsimp only [c]; rw [star_mul, star_star]
      rw [hsc]
      calc (w₁ * star w₁) * (w₄ * star w₁) * (w₄ * star w₄)
          = w₁ * (star w₁ * w₄) * star w₁ * (w₄ * star w₄) := by simp only [mul_assoc]
        _ = 0 := by rw [hw14, mul_zero, zero_mul, zero_mul]
    rw [ha, hb, sub_zero]
  have htl_ne : P * causalPropagator flipAut c * Q_tl ≠ 0 := by rw [htl_eq]; exact hc_ne
  exact ⟨flipAut, P, Q_sp, Q_tl, c, hflip_inv, hP, hQsp, hQtl, hPQsp, hQspP, hPQtl, hQtlP,
    hc_ne, hc_flip, hc_sq, hsp_zero,
    corner_mul_causalPropagator_eq_zero_of_mutually_uncoupled flipAut hP hQsp hPQsp hQspP
      hc_flip hc_sq hPcQsp hQspcP,
    htl_ne⟩

/-- Every `BoundedSystem` admits an asymmetric RG-fixed state `ω`, an off-fixed-point state `ψ`, a
depth-2 projection `R`, and a square-zero transition `c` such that the free two-point correlator
vanishes (`twoPointFwd φ 0 R (star c) = 0`) while the interacting forward correlator
`twoPointFwd φ c R (star c)` runs downward across two RG coarse-graining steps to the IR fixed-point
value. -/
theorem exists_rg_running_twoPointFwd_witness :
    ∃ (s₁ s₂ R c : B.Alg) (ω ψ : B.Alg →ₚ[ℂ] ℂ),
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      IsProjection R ∧ c * c = 0 ∧
      ω 1 = 1 ∧ ψ 1 = 1 ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ω = ω ∧
      B.rgPullback (B.weightedCoarseMap s₁ s₂ ω) ψ ≠ ψ ∧
      let L := B.weightedCoarseMap s₁ s₂ ω
      let ψ₁ := B.rgPullback L ψ
      let ψ₂ := B.rgPullback L ψ₁
      twoPointFwd ψ 0 R (star c) = 0 ∧
      twoPointFwd ω 0 R (star c) = 0 ∧
      0 < (twoPointFwd ω c R (star c)).re ∧
      (twoPointFwd ψ₂ c R (star c)).re = (twoPointFwd ω c R (star c)).re ∧
      (twoPointFwd ω c R (star c)).re < (twoPointFwd ψ₁ c R (star c)).re ∧
      (twoPointFwd ψ₁ c R (star c)).re < (twoPointFwd ψ c R (star c)).re := by
  rcases B.exists_asymmetric_rg_depth2_flow_witness with
    ⟨s₁, s₂, R, ω, ψ, h1, h2, hsum, _, hR, hReq, hω1, hψ1, _, _, _, hωfix, hψ_ne,
      hωR_pos, hψ2R_eq, hωR_lt_ψ1, hψ1R_lt_ψ⟩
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
  let c : B.Alg := s₁ * (s₁ * star s₂) * star s₁
  have hc_sq : c * c = 0 := by
    dsimp only [c]
    calc (s₁ * (s₁ * star s₂) * star s₁) * (s₁ * (s₁ * star s₂) * star s₁)
        = s₁ * s₁ * (star s₂ * (star s₁ * s₁) * s₁) * star s₂ * star s₁ := by
          simp only [mul_assoc]
      _ = s₁ * s₁ * (star s₂ * s₁) * star s₂ * star s₁ := by rw [h1, mul_one]
      _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
  have hR_sc : R * star c = 0 := by
    rw [hReq]; dsimp only [c]; rw [star_mul, star_mul, star_mul, star_star, star_star]
    calc s₁ * (s₁ * star s₁) * star s₁ * (s₁ * (s₂ * star s₁ * star s₁))
        = s₁ * s₁ * (star s₁ * (star s₁ * s₁) * s₂) * star s₁ * star s₁ := by
          simp only [mul_assoc]
      _ = s₁ * s₁ * (star s₁ * s₂) * star s₁ * star s₁ := by rw [h1, mul_one]
      _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
  have hR_c_sc : R * c * star c = R := by
    rw [hReq]; dsimp only [c]; rw [star_mul, star_mul, star_mul, star_star, star_star]
    have hmid1 : star s₁ * ((star s₁ * s₁) * s₁) = 1 := by rw [h1, one_mul, h1]
    have hmid2 : star s₂ * ((star s₁ * s₁) * s₂) = 1 := by rw [h1, one_mul, h2]
    calc s₁ * (s₁ * star s₁) * star s₁ * (s₁ * (s₁ * star s₂) * star s₁) *
          (s₁ * (s₂ * star s₁ * star s₁))
        = s₁ * s₁ * (star s₁ * ((star s₁ * s₁) * s₁)) *
            (star s₂ * ((star s₁ * s₁) * s₂)) * star s₁ * star s₁ := by
          simp only [mul_assoc]
      _ = s₁ * (s₁ * star s₁) * star s₁ := by
        rw [hmid1, hmid2, mul_one, mul_one]; simp only [mul_assoc]
  have h2pt : ∀ φ : B.Alg →ₚ[ℂ] ℂ, twoPointFwd φ c R (star c) = φ R := fun φ ↦ by
    unfold twoPointFwd
    rw [dirPropagator_eq_one_add_of_sq_eq_zero hc_sq, mul_add, add_mul, mul_one, hR_sc, zero_add,
      hR_c_sc]
  have hfree : ∀ φ : B.Alg →ₚ[ℂ] ℂ, twoPointFwd φ 0 R (star c) = 0 := fun φ ↦ by
    rw [twoPointFwd_zero, hR_sc, map_zero]
  refine ⟨s₁, s₂, R, c, ω, ψ, h1, h2, hsum, hR, hc_sq, hω1, hψ1, hωfix, hψ_ne,
    hfree ψ, hfree ω, ?_, ?_, ?_, ?_⟩
  · rw [h2pt ω]; exact hωR_pos
  · rw [h2pt, h2pt]; exact hψ2R_eq
  · rw [h2pt, h2pt]; exact hωR_lt_ψ1
  · rw [h2pt, h2pt]; exact hψ1R_lt_ψ

end BoundedSystem
