module

public import BoundedSystem.Foliation
public import BoundedSystem.Entropy

/-!
This module develops the GKSL / Lindblad dissipative layer for any `BoundedSystem`:

- Operator-scaled dissipator `dissipator L X = L* X L - (1/2) • (L* L X + X L* L)` and generator
  `lindbladGen H L X = innerDeriv H X + dissipator L X`.
- Carré du champ `carreDuChamp H L X Y = [L, X]* [L, Y]`, Leibniz cancellation of `H`, positivity
  `0 ≤ carreDuChamp H L X X`, and commutant characterization.
- Two-channel GKSL identities for `scaleShift s₁ s₂ X - X` and `binaryPinch P X - X`.
- Squared GNS seminorm decay identity
  `2 * (ω (X * lindbladGen H L X)).re = -gnsNormSq ω (L * X - X * L) ≤ 0` and witness
  `exists_open_quantum_lindblad_witness`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

section GeneralDissipation

variable {B : BoundedSystem.{u}}

/-- Operator-scaled GKSL dissipator `L* X L - (1/2) • (L* L X + X L* L)`. -/
noncomputable def dissipator (L X : B.Alg) : B.Alg :=
  star L * X * L - ((1 + 1 : ℂ)⁻¹) • (star L * L * X + X * (star L * L))

/-- Combined unitary + dissipative GKSL / Lindblad generator
`lindbladGen H L X = innerDeriv H X + dissipator L X`. -/
noncomputable def lindbladGen (H L X : B.Alg) : B.Alg :=
  innerDeriv H X + dissipator L X

/-- Algebraic carré du champ `L(X* Y) - L(X)* Y - X* L(Y)` of `lindbladGen H L`. -/
noncomputable def carreDuChamp (H L X Y : B.Alg) : B.Alg :=
  lindbladGen H L (star X * Y) - star (lindbladGen H L X) * Y - star X * lindbladGen H L Y

/-- Dyadic scale-growth dissipator `scaleShift s₁ s₂ X - X`. -/
def scaleDissipator (s₁ s₂ X : B.Alg) : B.Alg :=
  scaleShift s₁ s₂ X - X

/-- Projective dephasing dissipator `binaryPinch P X - X`. -/
def dephasingDissipator (P X : B.Alg) : B.Alg :=
  binaryPinch P X - X

@[simp]
theorem dissipator_one (L : B.Alg) : dissipator L 1 = 0 := by
  unfold dissipator
  rw [mul_one, mul_one, one_mul, ← two_smul ℂ (star L * L), smul_smul]
  have h2 : ((1 + 1 : ℂ)⁻¹) * (2 : ℂ) = 1 := by norm_num
  rw [h2, one_smul, sub_self]

@[simp]
theorem lindbladGen_one (H L : B.Alg) : lindbladGen H L 1 = 0 := by
  rw [lindbladGen, innerDeriv_one, dissipator_one, add_zero]

theorem dissipator_add (L X Y : B.Alg) :
    dissipator L (X + Y) = dissipator L X + dissipator L Y := by
  unfold dissipator
  simp only [mul_add, add_mul, smul_add]
  abel

theorem lindbladGen_add (H L X Y : B.Alg) :
    lindbladGen H L (X + Y) = lindbladGen H L X + lindbladGen H L Y := by
  rw [lindbladGen, lindbladGen, lindbladGen, map_add, dissipator_add]
  abel

theorem dissipator_star (L X : B.Alg) : star (dissipator L X) = dissipator L (star X) := by
  unfold dissipator
  have hhalf : star ((1 + 1 : ℂ)⁻¹) = (1 + 1 : ℂ)⁻¹ := by
    rw [star_inv₀, star_add, star_one]
  rw [star_sub, star_smul, hhalf, star_add, star_mul, star_mul, star_mul, star_mul, star_mul,
    star_mul, star_star, add_comm (star X * (star L * L)), ← mul_assoc (star L) (star X) L]

theorem lindbladGen_star {H : B.Alg} (hH : IsSelfAdjoint H) (L X : B.Alg) :
    star (lindbladGen H L X) = lindbladGen H L (star X) := by
  rw [lindbladGen, lindbladGen, star_add, innerDeriv_star hH, dissipator_star]

theorem dissipator_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (L X : B.Alg) :
    Φ (dissipator L X) = dissipator (Φ L) (Φ X) := by
  unfold dissipator
  simp only [map_sub, map_smul, map_add, map_mul, map_star]

theorem lindbladGen_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (H L X : B.Alg) :
    Φ (lindbladGen H L X) = lindbladGen (Φ H) (Φ L) (Φ X) := by
  unfold lindbladGen
  simp only [map_add, innerDeriv_apply, map_smul, map_sub, map_mul, dissipator_starAlgHom]

/-- The unitary part `H` cancels by the Leibniz rule, leaving
`carreDuChamp H L X Y = [L, X]* [L, Y]`. -/
theorem carreDuChamp_eq_comm_mul {H : B.Alg} (hH : IsSelfAdjoint H) (L X Y : B.Alg) :
    carreDuChamp H L X Y = star (L * X - X * L) * (L * Y - Y * L) := by
  unfold carreDuChamp lindbladGen
  rw [innerDeriv_mul, star_add, innerDeriv_star hH, dissipator_star]
  have hcancel :
      (innerDeriv H (star X) * Y + star X * innerDeriv H Y + dissipator L (star X * Y)) -
        (innerDeriv H (star X) + dissipator L (star X)) * Y -
        star X * (innerDeriv H Y + dissipator L Y) =
      dissipator L (star X * Y) - dissipator L (star X) * Y - star X * dissipator L Y := by
    simp only [add_mul, mul_add]
    abel
  rw [hcancel]
  unfold dissipator
  have h2 : ((1 + 1 : ℂ)⁻¹) + ((1 + 1 : ℂ)⁻¹) = (1 : ℂ) := by norm_num
  have h1 :
      (star L * (star X * Y) * L -
          ((1 + 1 : ℂ)⁻¹) • (star L * L * (star X * Y) + star X * Y * (star L * L))) -
        (star L * star X * L -
          ((1 + 1 : ℂ)⁻¹) • (star L * L * star X + star X * (star L * L))) * Y -
        star X * (star L * Y * L -
          ((1 + 1 : ℂ)⁻¹) • (star L * L * Y + Y * (star L * L))) =
      star L * star X * Y * L - star L * star X * L * Y - star X * star L * Y * L +
        (((1 + 1 : ℂ)⁻¹) + ((1 + 1 : ℂ)⁻¹)) • (star X * star L * L * Y) := by
    rw [add_smul]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm,
      mul_assoc]
    abel
  rw [h1, h2, one_smul, star_sub, star_mul, star_mul]
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

/-- `0 ≤ carreDuChamp H L X X` for self-adjoint `H`. -/
theorem carreDuChamp_self_nonneg {H : B.Alg} (hH : IsSelfAdjoint H) (L X : B.Alg) :
    (0 : B.Alg) ≤ carreDuChamp H L X X := by
  rw [carreDuChamp_eq_comm_mul hH]
  exact star_mul_self_nonneg (L * X - X * L)

/-- `carreDuChamp H L X X = 0` if and only if `L` commutes with `X`. -/
theorem carreDuChamp_eq_zero_iff_commute {H : B.Alg} (hH : IsSelfAdjoint H) (L X : B.Alg) :
    carreDuChamp H L X X = 0 ↔ Commute L X := by
  rw [carreDuChamp_eq_comm_mul hH]
  constructor
  · intro h0
    have hsq : ‖L * X - X * L‖ * ‖L * X - X * L‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hsq))
  · intro hcomm
    rw [sub_eq_zero.mpr hcomm.eq, mul_zero]

/-- Two-channel GKSL realization of the dyadic scale-growth dissipator `scaleShift s₁ s₂ X - X`
with jump operators `L₁ = star s₁`, `L₂ = star s₂`. -/
theorem dissipator_star_add_eq_scaleDissipator {s₁ s₂ : B.Alg}
    (hsum : s₁ * star s₁ + s₂ * star s₂ = 1) (X : B.Alg) :
    dissipator (star s₁) X + dissipator (star s₂) X = scaleDissipator s₁ s₂ X := by
  unfold dissipator scaleDissipator scaleShift
  rw [star_star, star_star]
  have h1 :
      (s₁ * X * star s₁ - ((1 + 1 : ℂ)⁻¹) • (s₁ * star s₁ * X + X * (s₁ * star s₁))) +
        (s₂ * X * star s₂ - ((1 + 1 : ℂ)⁻¹) • (s₂ * star s₂ * X + X * (s₂ * star s₂))) =
      (s₁ * X * star s₁ + s₂ * X * star s₂) -
        ((1 + 1 : ℂ)⁻¹) •
          ((s₁ * star s₁ + s₂ * star s₂) * X + X * (s₁ * star s₁ + s₂ * star s₂)) := by
    simp only [add_mul, mul_add, smul_add]
    abel
  rw [h1, hsum, one_mul, mul_one, ← two_smul ℂ X, smul_smul]
  have h2 : ((1 + 1 : ℂ)⁻¹) * (2 : ℂ) = 1 := by norm_num
  rw [h2, one_smul]

/-- Single-projection GKSL dissipator equals half of the projective dephasing dissipator
`binaryPinch P X - X`. -/
theorem dissipator_proj_eq_half_dephasingDissipator {P : B.Alg} (hP : IsProjection P) (X : B.Alg) :
    dissipator P X = ((1 + 1 : ℂ)⁻¹) • dephasingDissipator P X := by
  unfold dissipator dephasingDissipator binaryPinch
  rw [hP.2.star_eq, hP.1]
  have h2 : (1 : ℂ) = ((1 + 1 : ℂ)⁻¹) + ((1 + 1 : ℂ)⁻¹) := by norm_num
  calc P * X * P - ((1 + 1 : ℂ)⁻¹) • (P * X + X * P)
      = ((1 + 1 : ℂ)⁻¹) • ((P * X * P + P * X * P) - (P * X + X * P)) := by
        rw [smul_sub, smul_add ((1 + 1 : ℂ)⁻¹) (P * X * P), ← add_smul, ← h2, one_smul]
    _ = ((1 + 1 : ℂ)⁻¹) • (P * X * P + (1 - P) * X * (1 - P) - X) := by
        congr 1
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        abel

/-- Two-channel GKSL realization of projective dephasing `binaryPinch P X - X` with jump operators
`P` and `1 - P`. -/
theorem dissipator_proj_add_complement {P : B.Alg} (hP : IsProjection P) (X : B.Alg) :
    dissipator P X + dissipator (1 - P) X = dephasingDissipator P X := by
  rw [dissipator_proj_eq_half_dephasingDissipator hP,
    dissipator_proj_eq_half_dephasingDissipator hP.complement]
  have hsymm : dephasingDissipator (1 - P) X = dephasingDissipator P X := by
    unfold dephasingDissipator binaryPinch
    rw [sub_sub_cancel, add_comm]
  rw [hsymm, ← add_smul]
  have h2 : ((1 + 1 : ℂ)⁻¹) + ((1 + 1 : ℂ)⁻¹) = (1 : ℂ) := by norm_num
  rw [h2, one_smul]

/-- Every normal centralizer jump operator `L ∈ stateCentralizer ω` annihilates `ω` under
`dissipator L`. -/
theorem posMap_dissipator_eq_zero_of_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {L : B.Alg}
    (hL : L ∈ stateCentralizer ω) (hLn : L * star L = star L * L) (X : B.Alg) :
    ω (dissipator L X) = 0 := by
  unfold dissipator
  have hLL : star L * L ∈ stateCentralizer ω := mul_mem (star_mem hL) hL
  have h1 : ω (star L * X * L) = ω (star L * L * X) := by
    calc ω (star L * X * L) = ω (L * (star L * X)) := (hL (star L * X)).symm
      _ = ω (L * star L * X) := by rw [← mul_assoc]
      _ = ω (star L * L * X) := by rw [hLn]
  rw [map_sub, map_smul, map_add, h1, ← hLL X, ← two_smul ℂ (ω (star L * L * X)), smul_smul]
  have h2 : ((1 + 1 : ℂ)⁻¹) * (2 : ℂ) = 1 := by norm_num
  rw [h2, one_smul, sub_self]

/-- Every centralizer pair `H, L ∈ stateCentralizer ω` with `L` normal annihilates `ω` under
`lindbladGen H L`. -/
theorem posMap_lindbladGen_eq_zero_of_mem_stateCentralizer {ω : B.Alg →ₚ[ℂ] ℂ} {H L : B.Alg}
    (hH : H ∈ stateCentralizer ω) (hL : L ∈ stateCentralizer ω)
    (hLn : L * star L = star L * L) (X : B.Alg) :
    ω (lindbladGen H L X) = 0 := by
  rw [lindbladGen, map_add, innerDeriv_apply, map_smul, map_sub, hH X, sub_self, smul_zero,
    zero_add, posMap_dissipator_eq_zero_of_mem_stateCentralizer hL hLn]

/-- For centralizer `H, L` with `L` normal and `H, X` self-adjoint,
`2 * (ω (X * lindbladGen H L X)).re = -gnsNormSq ω (L * X - X * L)`. -/
theorem two_mul_re_posMap_mul_lindbladGen {ω : B.Alg →ₚ[ℂ] ℂ} {H L X : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hL_cent : L ∈ stateCentralizer ω)
    (hLn : L * star L = star L * L) (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X) :
    2 * (ω (X * lindbladGen H L X)).re = -gnsNormSq ω (L * X - X * L) := by
  have h0 : ω (lindbladGen H L (star X * X)) = 0 :=
    posMap_lindbladGen_eq_zero_of_mem_stateCentralizer hH_cent hL_cent hLn (star X * X)
  have hcdc :
      carreDuChamp H L X X =
        lindbladGen H L (star X * X) - lindbladGen H L X * X - X * lindbladGen H L X := by
    unfold carreDuChamp
    rw [lindbladGen_star hH, hX.star_eq]
  have hre_symm : (ω (lindbladGen H L X * X)).re = (ω (X * lindbladGen H L X)).re := by
    have hst : star (X * lindbladGen H L X) = lindbladGen H L X * X := by
      rw [star_mul, lindbladGen_star hH, hX.star_eq]
    rw [← hst, posMap_star ω, Complex.star_def, Complex.conj_re]
  have hpur : (ω (carreDuChamp H L X X)).re = gnsNormSq ω (L * X - X * L) := by
    rw [carreDuChamp_eq_comm_mul hH]
    rfl
  rw [hcdc, map_sub, map_sub, h0, zero_sub, Complex.sub_re, Complex.neg_re, hre_symm] at hpur
  linarith

/-- `(ω (X * lindbladGen H L X)).re ≤ 0` for centralizer `H, L` with `L` normal and self-adjoint
`H, X`. -/
theorem re_posMap_mul_lindbladGen_nonpos {ω : B.Alg →ₚ[ℂ] ℂ} {H L X : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hL_cent : L ∈ stateCentralizer ω)
    (hLn : L * star L = star L * L) (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X) :
    (ω (X * lindbladGen H L X)).re ≤ 0 := by
  have h := two_mul_re_posMap_mul_lindbladGen hH_cent hL_cent hLn hH hX
  have hnn : 0 ≤ gnsNormSq ω (L * X - X * L) := gnsNormSq_nonneg ω (L * X - X * L)
  linarith

/-- Non-Hermitian GKSL operator `exp (Complex.I • H - (1/2) • (star L * L))` combining unitary phase
`H` and dissipative damping `star L * L` on the same action scale. -/
noncomputable def dissipativeEvol (H L : B.Alg) : B.Alg :=
  NormedSpace.exp (Complex.I • H - ((1 + 1 : ℂ)⁻¹) • (star L * L))

@[simp]
theorem dissipativeEvol_zero_right (H : B.Alg) : dissipativeEvol H 0 = unitaryEvol H := by
  simp [dissipativeEvol, unitaryEvol]

theorem dissipativeEvol_eq_mul_of_commute {H L : B.Alg} (h : Commute H (star L * L)) :
    dissipativeEvol H L = unitaryEvol H * dissipativeEvol 0 L := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  unfold dissipativeEvol unitaryEvol
  have hc : Commute (Complex.I • H) (-((1 + 1 : ℂ)⁻¹ • (star L * L))) :=
    ((h.smul_left Complex.I).smul_right ((1 + 1 : ℂ)⁻¹)).neg_right
  rw [sub_eq_add_neg, NormedSpace.exp_add_of_commute hc, smul_zero, zero_sub]

theorem dissipativeEvol_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (H L : B.Alg) :
    Φ (dissipativeEvol H L) = dissipativeEvol (Φ H) (Φ L) := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  have hcont : Continuous Φ :=
    (Φ.toLinearMap.mkContinuous 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le Φ.toNonUnitalStarAlgHom x).continuous
  unfold dissipativeEvol
  calc Φ (NormedSpace.exp (Complex.I • H - ((1 + 1 : ℂ)⁻¹) • (star L * L)))
      = Φ.toRingHom (NormedSpace.exp (Complex.I • H - ((1 + 1 : ℂ)⁻¹) • (star L * L))) := rfl
    _ = NormedSpace.exp (Φ.toRingHom (Complex.I • H - ((1 + 1 : ℂ)⁻¹) • (star L * L))) :=
        NormedSpace.map_exp _ hcont _
    _ = NormedSpace.exp (Complex.I • Φ H - ((1 + 1 : ℂ)⁻¹) • (star (Φ L) * Φ L)) := by
        change NormedSpace.exp (Φ (Complex.I • H - ((1 + 1 : ℂ)⁻¹) • (star L * L))) = _
        simp only [map_sub, map_smul, map_mul, map_star]

/-- Unitality of `X ↦ star L * X * L - C * (star L * L * X + X * (star L * L))` at `X = 1` forces
`C = ((1 + 1 : ℂ)⁻¹) • 1` whenever `star L * L` admits a right inverse `V`. -/
theorem dissipator_coeff_unique {C L V : B.Alg} (hV : star L * L * V = 1)
    (hunital : star L * (1 : B.Alg) * L - C * (star L * L * 1 + 1 * (star L * L)) = 0) :
    C = ((1 + 1 : ℂ)⁻¹) • (1 : B.Alg) := by
  simp only [mul_one, one_mul] at hunital
  have heq : C * (star L * L + star L * L) = star L * L := (sub_eq_zero.mp hunital).symm
  have h2 : (2 : ℂ) • C = 1 := by
    have hm := congrArg (· * V) heq
    rw [mul_add, add_mul, mul_assoc C (star L * L) V, hV, mul_one, ← two_smul ℂ C] at hm
    exact hm
  calc C = ((1 + 1 : ℂ)⁻¹) • ((2 : ℂ) • C) := by rw [smul_smul]; norm_num
    _ = ((1 + 1 : ℂ)⁻¹) • (1 : B.Alg) := by rw [h2]

/-- Adding a second normal centralizer jump channel adds its nonpositive commutator GNS seminorm to
the decay rate. -/
theorem two_mul_re_posMap_mul_two_dissipators {ω : B.Alg →ₚ[ℂ] ℂ} {H L₁ L₂ X : B.Alg}
    (hH_cent : H ∈ stateCentralizer ω) (hL₁_cent : L₁ ∈ stateCentralizer ω)
    (hL₂_cent : L₂ ∈ stateCentralizer ω)
    (hL₁n : L₁ * star L₁ = star L₁ * L₁) (hL₂n : L₂ * star L₂ = star L₂ * L₂)
    (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X) :
    2 * (ω (X * (innerDeriv H X + dissipator L₁ X + dissipator L₂ X))).re =
      -(gnsNormSq ω (L₁ * X - X * L₁) + gnsNormSq ω (L₂ * X - X * L₂)) := by
  have h1 := two_mul_re_posMap_mul_lindbladGen hH_cent hL₁_cent hL₁n hH hX
  have h2 := two_mul_re_posMap_mul_lindbladGen (zero_mem (stateCentralizer ω)) hL₂_cent hL₂n
    (by change star (0 : B.Alg) = 0; exact star_zero B.Alg) hX
  unfold lindbladGen at h1 h2
  have h0 : innerDeriv (0 : B.Alg) X = 0 := by simp [innerDeriv_apply]
  rw [h0, zero_add] at h2
  rw [mul_add, map_add, Complex.add_re]
  linarith

/-- For faithful `ω`, two-channel GKSL decay vanishes if and only if `X` commutes with both normal
centralizer jump operators `L₁` and `L₂`. -/
theorem re_posMap_mul_two_dissipators_eq_zero_iff {ω : B.Alg →ₚ[ℂ] ℂ} {H L₁ L₂ X : B.Alg}
    (hfaith : IsFaithful ω) (hH_cent : H ∈ stateCentralizer ω)
    (hL₁_cent : L₁ ∈ stateCentralizer ω) (hL₂_cent : L₂ ∈ stateCentralizer ω)
    (hL₁n : L₁ * star L₁ = star L₁ * L₁) (hL₂n : L₂ * star L₂ = star L₂ * L₂)
    (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X) :
    (ω (X * (innerDeriv H X + dissipator L₁ X + dissipator L₂ X))).re = 0 ↔
      Commute L₁ X ∧ Commute L₂ X := by
  have hdec := two_mul_re_posMap_mul_two_dissipators hH_cent hL₁_cent hL₂_cent hL₁n hL₂n hH hX
  constructor
  · intro h0
    have hnn1 := gnsNormSq_nonneg ω (L₁ * X - X * L₁)
    have hnn2 := gnsNormSq_nonneg ω (L₂ * X - X * L₂)
    have hp1 : gnsNormSq ω (L₁ * X - X * L₁) = 0 := by linarith
    have hp2 : gnsNormSq ω (L₂ * X - X * L₂) = 0 := by linarith
    have hc : ∀ L : B.Alg, gnsNormSq ω (L * X - X * L) = 0 → Commute L X := fun L hp ↦ by
      have him : (ω (star (L * X - X * L) * (L * X - X * L))).im = 0 :=
        (Complex.nonneg_iff.mp (ω.map_nonneg (star_mul_self_nonneg (L * X - X * L)))).2.symm
      exact sub_eq_zero.mp (hfaith (L * X - X * L) (Complex.ext hp him))
    exact ⟨hc L₁ hp1, hc L₂ hp2⟩
  · rintro ⟨hc1, hc2⟩
    have hp1 : gnsNormSq ω (L₁ * X - X * L₁) = 0 := by
      rw [sub_eq_zero.mpr hc1.eq]; simp [gnsNormSq]
    have hp2 : gnsNormSq ω (L₂ * X - X * L₂) = 0 := by
      rw [sub_eq_zero.mpr hc2.eq]; simp [gnsNormSq]
    linarith

/-- Splitting any jump channel `L` through a Cuntz pair `(s₁, s₂)` refines the jump term by
`scaleShift s₁ s₂` while preserving the anticommutator damping term. -/
theorem dissipator_branch_split {s₁ s₂ : B.Alg} (hsum : s₁ * star s₁ + s₂ * star s₂ = 1)
    (L X : B.Alg) :
    dissipator (star s₁ * L) X + dissipator (star s₂ * L) X =
      star L * scaleShift s₁ s₂ X * L - ((1 + 1 : ℂ)⁻¹) • (star L * L * X + X * (star L * L)) := by
  unfold dissipator scaleShift
  have h1 : star (star s₁ * L) * X * (star s₁ * L) + star (star s₂ * L) * X * (star s₂ * L) =
      star L * (s₁ * X * star s₁ + s₂ * X * star s₂) * L := by
    simp only [star_mul, star_star, mul_add, add_mul, mul_assoc]
  have h2 : star (star s₁ * L) * (star s₁ * L) + star (star s₂ * L) * (star s₂ * L) =
      star L * L := by
    calc star (star s₁ * L) * (star s₁ * L) + star (star s₂ * L) * (star s₂ * L)
        = star L * (s₁ * star s₁ + s₂ * star s₂) * L := by
          simp only [star_mul, star_star, mul_add, add_mul, mul_assoc]
      _ = star L * L := by rw [hsum, mul_one]
  calc (star (star s₁ * L) * X * (star s₁ * L) -
          ((1 + 1 : ℂ)⁻¹) • (star (star s₁ * L) * (star s₁ * L) * X +
            X * (star (star s₁ * L) * (star s₁ * L)))) +
        (star (star s₂ * L) * X * (star s₂ * L) -
          ((1 + 1 : ℂ)⁻¹) • (star (star s₂ * L) * (star s₂ * L) * X +
            X * (star (star s₂ * L) * (star s₂ * L))))
      = (star (star s₁ * L) * X * (star s₁ * L) + star (star s₂ * L) * X * (star s₂ * L)) -
          ((1 + 1 : ℂ)⁻¹) • ((star (star s₁ * L) * (star s₁ * L) +
            star (star s₂ * L) * (star s₂ * L)) * X +
            X * (star (star s₁ * L) * (star s₁ * L) + star (star s₂ * L) * (star s₂ * L))) := by
        simp only [add_mul, mul_add, smul_add]; abel
    _ = star L * (s₁ * X * star s₁ + s₂ * X * star s₂) * L -
          ((1 + 1 : ℂ)⁻¹) • (star L * L * X + X * (star L * L)) := by rw [h1, h2]

/-- Three-channel GKSL dissipator identity for any ternary Cuntz splitting `(t₁, t₂, t₃)`. -/
theorem dissipator_ternary_star_add {t₁ t₂ t₃ : B.Alg}
    (hsum : t₁ * star t₁ + t₂ * star t₂ + t₃ * star t₃ = 1) (X : B.Alg) :
    dissipator (star t₁) X + dissipator (star t₂) X + dissipator (star t₃) X =
      ternaryScaleShift t₁ t₂ t₃ X - X := by
  unfold dissipator ternaryScaleShift
  simp only [star_star]
  have hL : (t₁ * star t₁ * X + X * (t₁ * star t₁)) + (t₂ * star t₂ * X + X * (t₂ * star t₂)) +
      (t₃ * star t₃ * X + X * (t₃ * star t₃)) = (2 : ℂ) • X := by
    calc (t₁ * star t₁ * X + X * (t₁ * star t₁)) + (t₂ * star t₂ * X + X * (t₂ * star t₂)) +
          (t₃ * star t₃ * X + X * (t₃ * star t₃))
        = (t₁ * star t₁ + t₂ * star t₂ + t₃ * star t₃) * X +
          X * (t₁ * star t₁ + t₂ * star t₂ + t₃ * star t₃) := by simp only [add_mul, mul_add]; abel
      _ = X + X := by rw [hsum, one_mul, mul_one]
      _ = (2 : ℂ) • X := (two_smul ℂ X).symm
  calc (t₁ * X * star t₁ - ((1 + 1 : ℂ)⁻¹) • (t₁ * star t₁ * X + X * (t₁ * star t₁))) +
        (t₂ * X * star t₂ - ((1 + 1 : ℂ)⁻¹) • (t₂ * star t₂ * X + X * (t₂ * star t₂))) +
        (t₃ * X * star t₃ - ((1 + 1 : ℂ)⁻¹) • (t₃ * star t₃ * X + X * (t₃ * star t₃)))
      = (t₁ * X * star t₁ + t₂ * X * star t₂ + t₃ * X * star t₃) -
          ((1 + 1 : ℂ)⁻¹) • ((t₁ * star t₁ * X + X * (t₁ * star t₁)) +
            (t₂ * star t₂ * X + X * (t₂ * star t₂)) +
            (t₃ * star t₃ * X + X * (t₃ * star t₃))) := by simp only [smul_add]; abel
    _ = (t₁ * X * star t₁ + t₂ * X * star t₂ + t₃ * X * star t₃) - X := by
        rw [hL, smul_smul]; norm_num

/-- Three-channel GKSL dephasing identity for orthogonal projections `P₁ + P₂ + P₃ = 1`. -/
theorem dissipator_ternary_proj_add {P₁ P₂ P₃ : B.Alg}
    (hP₁ : IsProjection P₁) (hP₂ : IsProjection P₂) (hP₃ : IsProjection P₃)
    (hsum : P₁ + P₂ + P₃ = 1) (X : B.Alg) :
    dissipator P₁ X + dissipator P₂ X + dissipator P₃ X = ternaryPinch P₁ P₂ P₃ X - X := by
  unfold dissipator ternaryPinch
  rw [hP₁.2.star_eq, hP₂.2.star_eq, hP₃.2.star_eq, hP₁.1, hP₂.1, hP₃.1]
  have hL : (P₁ * X + X * P₁) + (P₂ * X + X * P₂) + (P₃ * X + X * P₃) = (2 : ℂ) • X := by
    calc (P₁ * X + X * P₁) + (P₂ * X + X * P₂) + (P₃ * X + X * P₃)
        = (P₁ + P₂ + P₃) * X + X * (P₁ + P₂ + P₃) := by simp only [add_mul, mul_add]; abel
      _ = X + X := by rw [hsum, one_mul, mul_one]
      _ = (2 : ℂ) • X := (two_smul ℂ X).symm
  calc (P₁ * X * P₁ - ((1 + 1 : ℂ)⁻¹) • (P₁ * X + X * P₁)) +
        (P₂ * X * P₂ - ((1 + 1 : ℂ)⁻¹) • (P₂ * X + X * P₂)) +
        (P₃ * X * P₃ - ((1 + 1 : ℂ)⁻¹) • (P₃ * X + X * P₃))
      = (P₁ * X * P₁ + P₂ * X * P₂ + P₃ * X * P₃) -
          ((1 + 1 : ℂ)⁻¹) • ((P₁ * X + X * P₁) + (P₂ * X + X * P₂) + (P₃ * X + X * P₃)) := by
        simp only [smul_add]; abel
    _ = (P₁ * X * P₁ + P₂ * X * P₂ + P₃ * X * P₃) - X := by
        rw [hL, smul_smul]; norm_num

end GeneralDissipation

namespace BoundedSystem

variable (B : BoundedSystem.{u})

/-- Every `BoundedSystem` admits a faithful normalized state `ω`, a Cuntz splitting `(s₁, s₂)`,
a centralizer self-adjoint Hamiltonian `H`, a projection jump operator `P = s₁ * star s₁`, and a
self-adjoint element `X` witnessing simultaneous nontrivial unitary evolution
(`innerDeriv H X ≠ 0`), nontrivial dissipation (`dissipator P X ≠ 0`), positive carré du
champ (`0 < (ω (carreDuChamp H P X X)).re`), dissipative GNS seminorm decay
(`(ω (X * lindbladGen H P X)).re < 0`), and the two-channel scale-growth and dephasing GKSL
identities. -/
theorem exists_open_quantum_lindblad_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (s₁ s₂ H P X : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 ∧
      H ∈ stateCentralizer ω ∧ IsSelfAdjoint H ∧
      IsProjection P ∧ P ∈ stateCentralizer ω ∧
      IsSelfAdjoint X ∧
      innerDeriv H X ≠ 0 ∧
      dissipator P X ≠ 0 ∧
      carreDuChamp H P X X = star (P * X - X * P) * (P * X - X * P) ∧
      0 < (ω (carreDuChamp H P X X)).re ∧
      2 * (ω (X * lindbladGen H P X)).re = -gnsNormSq ω (P * X - X * P) ∧
      (ω (X * lindbladGen H P X)).re < 0 ∧
      dissipator (star s₁) X + dissipator (star s₂) X = scaleDissipator s₁ s₂ X ∧
      dissipator P X + dissipator (1 - P) X = dephasingDissipator P X := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, s₁, s₂, _, _, hω1, hfaith, _, _, _, _, _, _, _, _, h1, h2, h12, h21, hsum, _, _, _, _,
      hP_cent, hQ_cent, _, _, _, _⟩
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  let e : B.Alg := s₁ * star s₂
  let H : B.Alg := P - Q
  let X : B.Alg := e + star e
  have hP : IsProjection P :=
    ⟨by dsimp only [P]; rw [mul_assoc, ← mul_assoc (star s₁) s₁, h1, one_mul],
     by change star (s₁ * star s₁) = s₁ * star s₁; rw [star_mul, star_star]⟩
  have hPn : P * star P = star P * P := by rw [hP.2.star_eq]
  have hH_cent : H ∈ stateCentralizer ω := sub_mem hP_cent hQ_cent
  have hH_sa : IsSelfAdjoint H := by
    change star (P - Q) = P - Q
    rw [star_sub, hP.2.star_eq]
    dsimp only [Q]
    rw [star_mul, star_star]
  have hX_sa : IsSelfAdjoint X := by
    change star (e + star e) = e + star e
    rw [star_add, star_star, add_comm]
  have hPX : P * X = e := by
    dsimp only [P, X, e]
    rw [mul_add, star_mul, star_star]
    have ha : s₁ * star s₁ * (s₁ * star s₂) = s₁ * star s₂ := by
      calc s₁ * star s₁ * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
        _ = s₁ * star s₂ := by rw [h1, mul_one]
    have hb : s₁ * star s₁ * (s₂ * star s₁) = 0 := by
      calc s₁ * star s₁ * (s₂ * star s₁) = s₁ * (star s₁ * s₂) * star s₁ := by simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    rw [ha, hb, add_zero]
  have hXP : X * P = star e := by
    have h := congrArg star hPX
    simpa [star_mul, hP.2.star_eq, hX_sa.star_eq] using h
  have hcomm_PX : P * X - X * P = e - star e := by rw [hPX, hXP]
  have hcomm_ne : P * X - X * P ≠ 0 := by
    intro h0
    rw [hcomm_PX] at h0
    have heq : e = star e := sub_eq_zero.mp h0
    have hmul := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) heq
    have hl : star s₁ * e * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    have hr : star s₁ * star e * s₂ = 0 := by
      calc star s₁ * star (s₁ * star s₂) * s₂ = (star s₁ * s₂) * (star s₁ * s₂) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    rw [hl, hr] at hmul
    exact one_ne_zero hmul
  have hH_eq : H = (2 : ℂ) • P - 1 := by
    dsimp only [H, P, Q]
    rw [two_smul, ← hsum]
    abel
  have hcomm_HX : H * X - X * H = (2 : ℂ) • (P * X - X * P) := by
    rw [hH_eq]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hderiv_ne : innerDeriv H X ≠ 0 := by
    rw [innerDeriv_apply, hcomm_HX, smul_smul]
    intro h0
    have hne : Complex.I * (2 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by norm_num)
    exact hcomm_ne ((smul_eq_zero.mp h0).resolve_left hne)
  have hPXP : P * X * P = 0 := by
    rw [hPX]
    calc (s₁ * star s₂) * (s₁ * star s₁) = s₁ * (star s₂ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hdiss_eq : dissipator P X = (-((1 + 1 : ℂ)⁻¹)) • X := by
    unfold dissipator
    rw [hP.2.star_eq, hP.1, hPXP, hPX, hXP, zero_sub, ← neg_smul]
  have hdiss_ne : dissipator P X ≠ 0 := by
    rw [hdiss_eq]
    intro h0
    have hX0 : X = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    rw [hX0, mul_zero, zero_mul, sub_self] at hcomm_ne
    exact hcomm_ne rfl
  have hpur_pos : 0 < gnsNormSq ω (P * X - X * P) := by
    have hnn : 0 ≤ gnsNormSq ω (P * X - X * P) := gnsNormSq_nonneg ω (P * X - X * P)
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hre0 : (ω (star (P * X - X * P) * (P * X - X * P))).re = 0 := h0.symm
    have hpos : (0 : B.Alg) ≤ star (P * X - X * P) * (P * X - X * P) :=
      star_mul_self_nonneg (P * X - X * P)
    have him0 : (ω (star (P * X - X * P) * (P * X - X * P))).im = 0 :=
      (Complex.nonneg_iff.mp (ω.map_nonneg hpos)).2.symm
    have hω0 : ω (star (P * X - X * P) * (P * X - X * P)) = 0 :=
      Complex.ext hre0 him0
    exact hcomm_ne (hfaith (P * X - X * P) hω0)
  have hcdc_pos : 0 < (ω (carreDuChamp H P X X)).re := by
    rw [carreDuChamp_eq_comm_mul hH_sa]
    exact hpur_pos
  have hdecay_eq := two_mul_re_posMap_mul_lindbladGen hH_cent hP_cent hPn hH_sa hX_sa
  have hdecay_neg : (ω (X * lindbladGen H P X)).re < 0 := by linarith
  exact ⟨ω, s₁, s₂, H, P, X, hω1, hfaith, h1, h2, hsum, hH_cent, hH_sa, hP, hP_cent, hX_sa,
    hderiv_ne, hdiss_ne, carreDuChamp_eq_comm_mul hH_sa P X X, hcdc_pos, hdecay_eq, hdecay_neg,
    dissipator_star_add_eq_scaleDissipator hsum X,
    dissipator_proj_add_complement hP X⟩

end BoundedSystem
