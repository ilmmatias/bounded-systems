module

public import BoundedSystem.Dynamics

/-!
This module develops Pauli/Clifford algebraic relations and internal Pauli triples for any
`BoundedSystem`:

- Anticommutation and commutator identities for self-adjoint triples satisfying `X * Y = (-i) • Z`.
- Existence of an internal centralizer Pauli triple `(X, Y, Z)` with vanishing expectations and
  Klein-4 parities (`exists_pauli_triple`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralInvolutionDynamics

variable {B : BoundedSystem.{u}}

/-- Self-adjoint elements satisfying `X * Y = (-i) • Z` automatically anticommute. -/
theorem pauli_anticommute_of_mul {X Y Z : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hZ : IsSelfAdjoint Z) (hXY : X * Y = (-Complex.I) • Z) :
    X * Y + Y * X = 0 := by
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hX.star_eq, hY.star_eq, star_smul, hZ.star_eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg] at h
    exact h
  rw [hXY, hYX, neg_smul, neg_add_cancel]

/-- Self-adjoint elements satisfying `X * Y = (-i) • Z` obey `X * Y - Y * X = (-2i) • Z`. -/
theorem pauli_comm_of_mul {X Y Z : B.Alg} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hZ : IsSelfAdjoint Z) (hXY : X * Y = (-Complex.I) • Z) :
    X * Y - Y * X = ((-2 : ℂ) * Complex.I) • Z := by
  have hYX : Y * X = Complex.I • Z := by
    have h := congrArg star hXY
    rw [star_mul, hX.star_eq, hY.star_eq, star_smul, hZ.star_eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg] at h
    exact h
  rw [hXY, hYX, ← sub_smul]
  congr 1
  ring

/-- For any Pauli triple `(X, Y, Z)` (`Z * Z = 1`, `X * Y = (-Complex.I) • Z`), no nonzero element
`W` anywhere in `B.Alg` can anticommute with all three. -/
theorem pauli_no_fourth_anticommuting {X Y Z W : B.Alg}
    (hZsq : Z * Z = 1) (hXY : X * Y = (-Complex.I) • Z)
    (hWX : W * X + X * W = 0) (hWY : W * Y + Y * W = 0) (hWZ : W * Z + Z * W = 0) :
    W = 0 := by
  have h1 : W * X = -(X * W) := eq_neg_of_add_eq_zero_left hWX
  have h2 : W * Y = -(Y * W) := eq_neg_of_add_eq_zero_left hWY
  have h3 : W * Z = -(Z * W) := eq_neg_of_add_eq_zero_left hWZ
  have hXYZ : X * Y * Z = (-Complex.I) • (1 : B.Alg) := by
    rw [hXY, smul_mul_assoc, hZsq]
  have hflip : W * (X * Y * Z) = -((X * Y * Z) * W) := by
    calc W * (X * Y * Z) = (W * X) * Y * Z := by simp only [mul_assoc]
      _ = -(X * (W * Y) * Z) := by rw [h1]; simp only [neg_mul, mul_assoc]
      _ = X * Y * (W * Z) := by rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -((X * Y * Z) * W) := by rw [h3]; simp only [mul_neg, mul_assoc]
  rw [hXYZ, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at hflip
  have hsum : ((-2 : ℂ) * Complex.I) • W = 0 := by
    have h : (-Complex.I) • W + (-Complex.I) • W = 0 := by
      calc (-Complex.I) • W + (-Complex.I) • W
          = -((-Complex.I) • W) + (-Complex.I) • W := congrArg (· + (-Complex.I) • W) hflip
        _ = 0 := neg_add_cancel _
    rw [← add_smul] at h
    convert h using 2
    ring
  exact (smul_eq_zero.mp hsum).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

/-- Any two mutually commuting Pauli triples `(X₁, Y₁, Z₁)` and `(X₂, Y₂, Z₂)` generate a 4D
Dirac–Lorentz Clifford system `(Γ₁, Γ₂, Γ₃, Γ₄)` with chiral grading `Γ₅` (`Γᵢ² = 1`, all 10 pairs
anticommuting) and Lorentz-signature gamma matrices `γ₀² = 1`, `γ₁² = γ₂² = γ₃² = -1`. -/
theorem clifford4_of_commuting_pauli {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : B.Alg}
    (hX₁ : IsSelfAdjoint X₁) (hY₁ : IsSelfAdjoint Y₁) (hZ₁ : IsSelfAdjoint Z₁)
    (hX₂ : IsSelfAdjoint X₂) (hY₂ : IsSelfAdjoint Y₂) (hZ₂ : IsSelfAdjoint Z₂)
    (hX₁sq : X₁ * X₁ = 1) (hY₁sq : Y₁ * Y₁ = 1) (hZ₁sq : Z₁ * Z₁ = 1)
    (hX₂sq : X₂ * X₂ = 1) (hY₂sq : Y₂ * Y₂ = 1) (hZ₂sq : Z₂ * Z₂ = 1)
    (h12_1 : X₁ * Y₁ + Y₁ * X₁ = 0) (h13_1 : X₁ * Z₁ + Z₁ * X₁ = 0)
    (h23_1 : Y₁ * Z₁ + Z₁ * Y₁ = 0) (h12_2 : X₂ * Y₂ + Y₂ * X₂ = 0)
    (h13_2 : X₂ * Z₂ + Z₂ * X₂ = 0) (h23_2 : Y₂ * Z₂ + Z₂ * Y₂ = 0)
    (hcX₁X₂ : Commute X₁ X₂) (hcX₁Y₂ : Commute X₁ Y₂) (hcX₁Z₂ : Commute X₁ Z₂)
    (hcY₁X₂ : Commute Y₁ X₂) (hcY₁Y₂ : Commute Y₁ Y₂) (hcY₁Z₂ : Commute Y₁ Z₂)
    (hcZ₁X₂ : Commute Z₁ X₂) (hcZ₁Y₂ : Commute Z₁ Y₂) (hcZ₁Z₂ : Commute Z₁ Z₂) :
    let Γ₁ : B.Alg := X₁
    let Γ₂ : B.Alg := Y₁
    let Γ₃ : B.Alg := Z₁ * X₂
    let Γ₄ : B.Alg := Z₁ * Y₂
    let Γ₅ : B.Alg := Z₁ * Z₂
    IsSelfAdjoint Γ₁ ∧ IsSelfAdjoint Γ₂ ∧ IsSelfAdjoint Γ₃ ∧ IsSelfAdjoint Γ₄ ∧
    IsSelfAdjoint Γ₅ ∧
    Γ₁ * Γ₁ = 1 ∧ Γ₂ * Γ₂ = 1 ∧ Γ₃ * Γ₃ = 1 ∧ Γ₄ * Γ₄ = 1 ∧ Γ₅ * Γ₅ = 1 ∧
    Γ₁ * Γ₂ + Γ₂ * Γ₁ = 0 ∧ Γ₁ * Γ₃ + Γ₃ * Γ₁ = 0 ∧ Γ₁ * Γ₄ + Γ₄ * Γ₁ = 0 ∧
    Γ₂ * Γ₃ + Γ₃ * Γ₂ = 0 ∧ Γ₂ * Γ₄ + Γ₄ * Γ₂ = 0 ∧ Γ₃ * Γ₄ + Γ₄ * Γ₃ = 0 ∧
    Γ₅ * Γ₁ + Γ₁ * Γ₅ = 0 ∧ Γ₅ * Γ₂ + Γ₂ * Γ₅ = 0 ∧ Γ₅ * Γ₃ + Γ₃ * Γ₅ = 0 ∧
    Γ₅ * Γ₄ + Γ₄ * Γ₅ = 0 ∧
    Γ₄ * Γ₄ = 1 ∧
    (Complex.I • Γ₁) * (Complex.I • Γ₁) = -1 ∧
    (Complex.I • Γ₂) * (Complex.I • Γ₂) = -1 ∧
    (Complex.I • Γ₃) * (Complex.I • Γ₃) = -1 := by
  have hsa_mul : ∀ {a b : B.Alg}, IsSelfAdjoint a → IsSelfAdjoint b → Commute a b →
      IsSelfAdjoint (a * b) := fun {a b} ha hb hc ↦ by
    change star (a * b) = a * b; rw [star_mul, ha.star_eq, hb.star_eq, hc.eq]
  have hsq_mul : ∀ {a b : B.Alg}, a * a = 1 → b * b = 1 → Commute a b →
      (a * b) * (a * b) = 1 := fun {a b} ha hb hc ↦ by
    calc (a * b) * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
      _ = (a * a) * (b * b) := by rw [← hc.eq]; simp only [mul_assoc]
      _ = 1 := by rw [ha, hb, mul_one]
  have hanti_L : ∀ {a b c : B.Alg}, a * b + b * a = 0 → Commute a c →
      a * (b * c) + (b * c) * a = 0 := fun {a b c} hab hac ↦ by
    calc a * (b * c) + (b * c) * a = a * b * c + b * (c * a) := by simp only [mul_assoc]
      _ = (a * b + b * a) * c := by rw [← hac.eq, add_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hab, zero_mul]
  have hanti_R : ∀ {a b c : B.Alg}, a * a = 1 → b * c + c * b = 0 →
      Commute a b → Commute a c → (a * b) * (a * c) + (a * c) * (a * b) = 0 :=
    fun {a b c} ha hbc hab hac ↦ by
      calc (a * b) * (a * c) + (a * c) * (a * b)
          = a * (b * a) * c + a * (c * a) * b := by simp only [mul_assoc]
        _ = (a * a) * (b * c + c * b) := by
              rw [← hab.eq, ← hac.eq, mul_add]; simp only [mul_assoc]
        _ = 0 := by rw [ha, hbc, mul_zero]
  have him : ∀ {a : B.Alg}, a * a = 1 → (Complex.I • a) * (Complex.I • a) = -1 := fun {a} ha ↦ by
    rw [smul_mul_smul_comm, Complex.I_mul_I, ha, neg_smul, one_smul]
  have hΓ₃sq := hsq_mul hZ₁sq hX₂sq hcZ₁X₂
  have hΓ₄sq := hsq_mul hZ₁sq hY₂sq hcZ₁Y₂
  have hΓ₅sq := hsq_mul hZ₁sq hZ₂sq hcZ₁Z₂
  refine ⟨hX₁, hY₁, hsa_mul hZ₁ hX₂ hcZ₁X₂, hsa_mul hZ₁ hY₂ hcZ₁Y₂, hsa_mul hZ₁ hZ₂ hcZ₁Z₂,
    hX₁sq, hY₁sq, hΓ₃sq, hΓ₄sq, hΓ₅sq,
    h12_1, hanti_L h13_1 hcX₁X₂, hanti_L h13_1 hcX₁Y₂,
    hanti_L h23_1 hcY₁X₂, hanti_L h23_1 hcY₁Y₂, hanti_R hZ₁sq h12_2 hcZ₁X₂ hcZ₁Y₂,
    by rw [add_comm]; exact hanti_L h13_1 hcX₁Z₂,
    by rw [add_comm]; exact hanti_L h23_1 hcY₁Z₂,
    hanti_R hZ₁sq (by rw [add_comm]; exact h13_2) hcZ₁Z₂ hcZ₁X₂,
    hanti_R hZ₁sq (by rw [add_comm]; exact h23_2) hcZ₁Z₂ hcZ₁Y₂,
    hΓ₄sq, him hX₁sq, him hY₁sq, him hΓ₃sq⟩

end GeneralInvolutionDynamics

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` contains a Klein-4-invariant normalized state `ω`, Klein-4 symmetries
`(flipAut, signAut)`, and a centralizer self-adjoint Pauli triple `(X, Y, Z)` satisfying the
Clifford anticommutation, product, Klein-4 parity, and vanishing-expectation identities. -/
theorem exists_pauli_triple :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (flipAut signAut : B.Alg ≃⋆ₐ[ℂ] B.Alg) (X Y Z : B.Alg),
      ω 1 = 1 ∧
      (∀ a : B.Alg, ω (flipAut a) = ω a) ∧
      (∀ a : B.Alg, ω (signAut a) = ω a) ∧
      X ∈ stateCentralizer ω ∧ Y ∈ stateCentralizer ω ∧ Z ∈ stateCentralizer ω ∧
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
      X * X = 1 ∧ Y * Y = 1 ∧ Z * Z = 1 ∧
      X * Y = (-Complex.I) • Z ∧ Z * X = (-Complex.I) • Y ∧
      X * Y + Y * X = 0 ∧ Z * X + X * Z = 0 ∧
      flipAut X = X ∧ flipAut Y = -Y ∧ flipAut Z = -Z ∧
      signAut X = X ∧ signAut Y = Y ∧ signAut Z = Z ∧
      ω X = 0 ∧ ω Y = 0 ∧ ω Z = 0 := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, flipAut, signAut, hω1, _, hflip_inv, _, _, _, _, hωflip, hωsign, _, h1, h2, h12,
      h21, hsum, hflip1, hsign1, hsign2, _, hc11, hc22, hc12, _, _, hω12⟩
  have hflip2 : flipAut s₂ = s₁ := by
    rw [← hflip1, hflip_inv]
  let e : B.Alg := s₁ * star s₂
  let X : B.Alg := symGenOf e
  let Y : B.Alg := fluxGenOf e
  let Z : B.Alg := s₁ * star s₁ - s₂ * star s₂
  have hX_sa : IsSelfAdjoint X := isSelfAdjoint_symGenOf e
  have hY_sa : IsSelfAdjoint Y := isSelfAdjoint_fluxGenOf e
  have hZ_sa : IsSelfAdjoint Z := by
    change star (s₁ * star s₁ - s₂ * star s₂) = s₁ * star s₁ - s₂ * star s₂
    rw [star_sub, star_mul, star_mul, star_star, star_star]
  have he2 : e * e = 0 := by
    calc
      e * e = s₁ * (star s₂ * s₁) * star s₂ := by simp only [e, mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hes2 : star e * star e = 0 := by
    have h := congrArg star he2
    simpa [star_mul] using h
  have hes : e * star e = s₁ * star s₁ := by
    calc
      e * star e = s₁ * (star s₂ * s₂) * star s₁ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₁ * star s₁ := by rw [h2, mul_one]
  have hse : star e * e = s₂ * star s₂ := by
    calc
      star e * e = s₂ * (star s₁ * s₁) * star s₂ := by
        simp only [e, star_mul, star_star, mul_assoc]
      _ = s₂ * star s₂ := by rw [h1, mul_one]
  have hX_sq : X * X = 1 := by
    change (e + star e) * (e + star e) = 1
    rw [add_mul, mul_add, mul_add, he2, hes2, hes, hse, zero_add, add_zero, hsum]
  have hY_sq : Y * Y = 1 := by
    change (Complex.I • (e - star e)) * (Complex.I • (e - star e)) = 1
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sub_mul, mul_sub, mul_sub, he2, hes2,
      hes, hse, zero_sub, sub_zero]
    calc
      -(-(s₁ * star s₁) - s₂ * star s₂) = s₁ * star s₁ + s₂ * star s₂ := by abel
      _ = 1 := hsum
  have hp1 : (s₁ * star s₁) * (s₁ * star s₁) = s₁ * star s₁ := by
    calc
      (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  have hp2 : (s₂ * star s₂) * (s₂ * star s₂) = s₂ * star s₂ := by
    calc
      (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [h2, mul_one]
  have hp12 : (s₁ * star s₁) * (s₂ * star s₂) = 0 := by
    calc
      (s₁ * star s₁) * (s₂ * star s₂) = s₁ * (star s₁ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hp21 : (s₂ * star s₂) * (s₁ * star s₁) = 0 := by
    calc
      (s₂ * star s₂) * (s₁ * star s₁) = s₂ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hZ_sq : Z * Z = 1 := by
    rw [show Z = s₁ * star s₁ - s₂ * star s₂ from rfl, sub_mul, mul_sub, mul_sub, hp1, hp2, hp12,
      hp21, sub_zero, zero_sub, sub_neg_eq_add, hsum]
  have hXY : X * Y = (-Complex.I) • Z := by
    change (e + star e) * (Complex.I • (e - star e)) = (-Complex.I) • Z
    rw [mul_smul_comm, add_mul, mul_sub, mul_sub, he2, hes2, hes, hse, zero_sub, sub_zero,
      neg_smul, ← smul_neg]
    congr 1
    dsimp only [Z]
    abel
  have hZX : Z * X = (-Complex.I) • Y := by
    have h1e : (s₁ * star s₁) * e = e := by
      calc
        (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
        _ = e := by rw [h1, mul_one]
    have h2e : (s₂ * star s₂) * e = 0 := by
      calc
        (s₂ * star s₂) * (s₁ * star s₂) = s₂ * (star s₂ * s₁) * star s₂ := by simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    have hes_eq : star e = s₂ * star s₁ := by simp only [e, star_mul, star_star]
    have h1es : (s₁ * star s₁) * star e = 0 := by
      rw [hes_eq]
      calc
        (s₁ * star s₁) * (s₂ * star s₁) = s₁ * (star s₁ * s₂) * star s₁ := by simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    have h2es : (s₂ * star s₂) * star e = star e := by
      rw [hes_eq]
      calc
        (s₂ * star s₂) * (s₂ * star s₁) = s₂ * (star s₂ * s₂) * star s₁ := by simp only [mul_assoc]
        _ = s₂ * star s₁ := by rw [h2, mul_one]
    change (s₁ * star s₁ - s₂ * star s₂) * (e + star e) = (-Complex.I) • (Complex.I • (e - star e))
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, sub_mul, mul_add, mul_add,
      h1e, h1es, h2e, h2es, add_zero, zero_add]
  have hflipX : flipAut X = X := by
    change flipAut (e + star e) = e + star e
    rw [map_add, map_star, show flipAut e = star e by
      simp only [e, map_mul, map_star, hflip1, hflip2, star_mul, star_star], star_star, add_comm]
  have hflipY : flipAut Y = -Y := by
    change flipAut (Complex.I • (e - star e)) = -(Complex.I • (e - star e))
    rw [map_smul, map_sub, map_star, show flipAut e = star e by
      simp only [e, map_mul, map_star, hflip1, hflip2, star_mul, star_star], star_star, ← smul_neg,
      neg_sub]
  have hflipZ : flipAut Z = -Z := by
    change flipAut (s₁ * star s₁ - s₂ * star s₂) = -(s₁ * star s₁ - s₂ * star s₂)
    rw [map_sub, map_mul, map_mul, map_star, map_star, hflip1, hflip2, neg_sub]
  have hsign_e : signAut e = e := by
    simp only [e, map_mul, map_star, hsign1, hsign2, star_neg, neg_mul, mul_neg, neg_neg]
  have hsignX : signAut X = X := by
    change signAut (e + star e) = e + star e
    rw [map_add, map_star, hsign_e]
  have hsignY : signAut Y = Y := by
    change signAut (Complex.I • (e - star e)) = Complex.I • (e - star e)
    rw [map_smul, map_sub, map_star, hsign_e]
  have hsignZ : signAut Z = Z := by
    change signAut (s₁ * star s₁ - s₂ * star s₂) = s₁ * star s₁ - s₂ * star s₂
    simp only [map_sub, map_mul, map_star, hsign1, hsign2, star_neg, neg_mul, mul_neg, neg_neg]
  have hωX : ω X = 0 := by
    change ω (e + star e) = 0
    have hωes : ω (star e) = 0 := by
      have h := congrArg star hω12
      rwa [← posMap_star ω, star_zero] at h
    rw [map_add, hω12, hωes, add_zero]
  have hωY : ω Y = 0 := posMap_eq_zero_of_aut_odd hωflip hflipY
  have hωZ : ω Z = 0 := posMap_eq_zero_of_aut_odd hωflip hflipZ
  have hX_cent : X ∈ stateCentralizer ω := add_mem hc12 (star_mem hc12)
  have hY_cent : Y ∈ stateCentralizer ω :=
    SMulMemClass.smul_mem _ (sub_mem hc12 (star_mem hc12))
  have hZ_cent : Z ∈ stateCentralizer ω := sub_mem hc11 hc22
  exact ⟨ω, flipAut, signAut, X, Y, Z, hω1, hωflip, hωsign, hX_cent, hY_cent, hZ_cent, hX_sa,
    hY_sa, hZ_sa, hX_sq, hY_sq, hZ_sq, hXY, hZX, pauli_anticommute_of_mul hX_sa hY_sa hZ_sa hXY,
    pauli_anticommute_of_mul hZ_sa hX_sa hY_sa hZX, hflipX, hflipY, hflipZ,
    hsignX, hsignY, hsignZ, hωX, hωY, hωZ⟩

end BoundedSystem
