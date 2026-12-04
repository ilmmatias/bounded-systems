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
  `exists_schwinger_dyson_witness`, `exists_pauli_jordan_lightcone`).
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

/-- The directed propagator `dirPropagator` is covariant under the binary scale shift
`scaleShift s₁ s₂`. -/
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
  rcases B.exists_dir_causalDecay_pos with ⟨s₁, s₂, f, hf_dir, hf_ne, hsq, hpos⟩
  exact ⟨s₁, s₂, f, hf_dir, hf_ne, hsq, hpos, norm_dirPropagator_le_of_sq_eq_zero hsq⟩

/-- `B` admits a nontrivial complementary local net (`P` and `1 - P`) carrying commuting localized
self-adjoint unitaries `U₁, U₂` that preserve their own region and act trivially on the
complementary region. -/
theorem exists_local_net_dynamics :
    ∃ (P : B.Alg) (hP : IsProjection P) (U₁ U₂ : B.Alg),
      U₁ ∈ localizedSubalgebra P hP ∧
      U₂ ∈ localizedSubalgebra (1 - P) hP.complement ∧
      star U₁ * U₁ = 1 ∧ U₁ * star U₁ = 1 ∧
      star U₂ * U₂ = 1 ∧ U₂ * star U₂ = 1 ∧
      (∀ X ∈ localizedSubalgebra P hP,
        U₁ * X * star U₁ ∈ localizedSubalgebra P hP ∧
        U₂ * X * star U₂ = X) ∧
      (∀ X : B.Alg, U₁ * (U₂ * X * star U₂) * star U₁ = U₂ * (U₁ * X * star U₁) * star U₂) := by
  rcases B.exists_binary_local_net with ⟨P, hP, _, _, _, _, _, _⟩
  let U₁ : B.Alg := 1 - (2 : ℂ) • P
  let U₂ : B.Alg := 1 - (2 : ℂ) • (1 - P)
  have h2s : star (2 : ℂ) = (2 : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
  have hU₁_mem : U₁ ∈ localizedSubalgebra P hP :=
    sub_mem (one_mem _) (SMulMemClass.smul_mem _ (self_mem_localizedSubalgebra hP))
  have hU₂_mem : U₂ ∈ localizedSubalgebra (1 - P) hP.complement :=
    sub_mem (one_mem _) (SMulMemClass.smul_mem _ (self_mem_localizedSubalgebra hP.complement))
  have hU₁_sa : star U₁ = U₁ := by
    dsimp only [U₁]; rw [star_sub, star_one, star_smul, h2s, hP.2.star_eq]
  have hU₂_sa : star U₂ = U₂ := by
    dsimp only [U₂]; rw [star_sub, star_one, star_smul, h2s, hP.complement.2.star_eq]
  have hU₁_sq : U₁ * U₁ = 1 := by
    dsimp only [U₁]
    simp only [two_smul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hP.1]
    abel
  have hU₂_sq : U₂ * U₂ = 1 := by
    dsimp only [U₂]
    simp only [two_smul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hP.1]
    abel
  have hU₁_L : star U₁ * U₁ = 1 := by rw [hU₁_sa, hU₁_sq]
  have hU₁_R : U₁ * star U₁ = 1 := by rw [hU₁_sa, hU₁_sq]
  have hU₂_L : star U₂ * U₂ = 1 := by rw [hU₂_sa, hU₂_sq]
  have hU₂_R : U₂ * star U₂ = 1 := by rw [hU₂_sa, hU₂_sq]
  exact ⟨P, hP, U₁, U₂, hU₁_mem, hU₂_mem, hU₁_L, hU₁_R, hU₂_L, hU₂_R,
    fun X hX ↦ ⟨unitary_conj_mem_localizedSubalgebra hP hU₁_mem hX,
      unitary_conj_eq_of_orthogonal_proj hP hP.complement hP.mul_complement hU₂_R hU₂_mem hX⟩,
    fun X ↦ unitary_conj_comm_of_orthogonal_proj hP hP.complement hP.mul_complement
      hU₁_mem hU₂_mem X⟩

/-- `B` admits a normalized faithful state `ω`, a projection `P`, and a nonzero square-zero
directed transition `c ∈ B.dirOf s₁ s₂` satisfying the left and right Schwinger–Dyson equations with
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

/-- `B` admits a time-reversal involution `Φ`, orthogonal projections `P, Q`, and square-zero
transitions `c_sp` (spacelike, uncoupled) and `c_tl` (timelike, coupled) with
`P * causalPropagator Φ c_sp * Q = 0` and `P * causalPropagator Φ c_tl * Q ≠ 0`. -/
theorem exists_pauli_jordan_lightcone :
    ∃ (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (P Q c_sp c_tl : B.Alg),
      (∀ x : B.Alg, Φ (Φ x) = x) ∧
      IsProjection P ∧ IsProjection Q ∧ P * Q = 0 ∧ Q * P = 0 ∧
      Φ c_sp = star c_sp ∧ c_sp * c_sp = 0 ∧
      Φ c_tl = star c_tl ∧ c_tl * c_tl = 0 ∧
      P * causalPropagator Φ c_sp * Q = 0 ∧
      (∀ x y : B.Alg, (P * x * P) * causalPropagator Φ c_sp * (Q * y * Q) = 0) ∧
      P * causalPropagator Φ c_tl * Q ≠ 0 := by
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
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  let c_tl : B.Alg := s₁ * star s₂
  have hP : IsProjection P :=
    ⟨by calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hQ : IsProjection Q :=
    ⟨by calc (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by
              simp only [mul_assoc]
          _ = s₂ * star s₂ := by rw [h2, mul_one],
     by change star (s₂ * star s₂) = s₂ * star s₂; rw [star_mul, star_star]⟩
  have hPQ : P * Q = 0 := by
    calc (s₁ * star s₁) * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hQP : Q * P = 0 := by
    calc (s₂ * star s₂) * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hctl_flip : flipAut c_tl = star c_tl := by
    change flipAut (s₁ * star s₂) = star (s₁ * star s₂)
    rw [map_mul, map_star, hflip, hflip2, star_mul, star_star]
  have hctl_sq : c_tl * c_tl = 0 := by
    calc (s₁ * star s₂) * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hctl_star_sq : star c_tl * star c_tl = 0 := by rw [← star_mul, hctl_sq, star_zero]
  have hPcQ : P * causalPropagator flipAut c_tl * Q = c_tl := by
    rw [causalPropagator, bwdPropagator_eq_dirPropagator, hctl_flip,
      dirPropagator_eq_one_add_of_sq_eq_zero hctl_sq,
      dirPropagator_eq_one_add_of_sq_eq_zero hctl_star_sq]
    have h1' : P * (1 + c_tl) * Q = c_tl := by
      rw [mul_add, add_mul, mul_one, hPQ, zero_add]
      calc (s₁ * star s₁) * (s₁ * star s₂) * (s₂ * star s₂)
          = s₁ * (star s₁ * s₁) * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
        _ = c_tl := by rw [h1, h2, mul_one, mul_one]
    have h2' : P * (1 + star c_tl) * Q = 0 := by
      rw [mul_add, add_mul, mul_one, hPQ, zero_add]
      dsimp only [P, Q, c_tl]; rw [star_mul, star_star]
      calc (s₁ * star s₁) * (s₂ * star s₁) * (s₂ * star s₂)
          = s₁ * (star s₁ * s₂) * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    rw [mul_sub, sub_mul, h1', h2', sub_zero]
  have hctl_ne : c_tl ≠ 0 := by
    intro h0
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
    simp only [c_tl, mul_zero, zero_mul] at h
    have heq : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    rw [heq] at h; exact one_ne_zero h
  refine ⟨flipAut, P, Q, 0, c_tl, hflip_inv, hP, hQ, hPQ, hQP,
    by rw [map_zero, star_zero], mul_zero 0, hctl_flip, hctl_sq,
    proj_mul_causalPropagator_eq_zero_of_mutually_uncoupled flipAut hP hQ hPQ hQP
      (by rw [map_zero, star_zero]) (mul_zero 0) (by simp) (by simp),
    fun x y ↦ corner_mul_causalPropagator_eq_zero_of_mutually_uncoupled flipAut hP hQ hPQ hQP
      (by rw [map_zero, star_zero]) (mul_zero 0) (by simp) (by simp) x y,
    by rw [hPcQ]; exact hctl_ne⟩

end BoundedSystem
