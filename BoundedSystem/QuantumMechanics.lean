module

public import BoundedSystem.QuantumUncertainty
public import BoundedSystem.Fractional
public import BoundedSystem.SpectralSymmetry
public import BoundedSystem.Dynamics
public import BoundedSystem.MartinLevy

/-!
This module develops Heisenberg mechanics and its thermal/Doob/Martin-Levy bridge for any
`BoundedSystem`:

- Conservation of the Hamiltonian (`heisenbergEvol_self`), time-reversal inverse
  (`heisenbergEvol_symm`), `*-endomorphism` covariance (`heisenbergEvol_starAlgHom`), composition
  for commuting generators (`heisenbergConj_add_of_commute`), and inner-derivation covariance
  (`heisenbergEvol_innerDeriv`).
- Unitarity modulus (`opAbs_unitaryEvol`), functional-calculus covariance for `opSqrt` and `opAbs`
  (`heisenbergEvol_opSqrt_star_mul`, `heisenbergEvol_opAbs`), isospectrality
  (`heisenbergEvol_spectrum`), and spectral reflection symmetry (`heisenbergEvol_spectrum_neg_eq`).
- Heisenberg covariance of dispersion (`heisenbergEvol_opDispersion`), Robertson-Schrödinger
  commutator uncertainty (`heisenbergEvol_uncertainty`), and preservation of the
  `symGenOf`/`fluxGenOf` normality criterion (`innerDeriv_symGenOf_fluxGenOf_heisenbergEvol_iff`).
- Liouvillian-semigroup bridge (`markovSemigroup_adOp_eq_holoEvol_conj`,
  `markovSemigroup_adOp_I_eq_heisenbergEvol`, `markovSemigroup_adOp_kms_factor`), thermal Doob
  intertwining (`doobSim_adOp_holoEvol`, `doobSim_adOp_holoEvol_of_commute`,
  `doobSim_heisenbergEvol_holoEvol`), resolvent and Bernstein subordination of `innerDeriv`
  (`markovResolvent_adOp_self`, `markovResolvent_adOp_doobSim`, `levySubordGen_adOp_self`),
  and Heisenberg covariance of `markovResolvent` and `schurProj` (`markovResolvent_heisenbergConj`,
  `markovResolvent_adOp_heisenbergConj`, `schurProj_heisenbergConj`).
- Fractional/subordinated Heisenberg dynamics (`levySubordSemigroup_adOp_spec`) and coinciding
  Schrödinger-Heisenberg for both standard and Bernstein-subordinated propagators
  (`markovSemigroup_leftMulCLM_I_eq_unitaryEvol`, `markovSemigroup_adOp_eq_left_right_schrodinger`,
  `levySubordSemigroup_leftMulCLM_holoEvol`,
  `levySubordSemigroup_neg_rightMulCLM_holoEvol`,
  `levySubordSemigroup_schrodinger_heisenberg_coincide`).
-/

@[expose] public section

open scoped ComplexOrder
open BoundedSystem

universe u

section QuantumMechanics

variable {B : BoundedSystem.{u}}

/-- Heisenberg evolution fixes its own Hamiltonian `H`. -/
theorem heisenbergEvol_self {H : B.Alg} (hH : IsSelfAdjoint H) :
    heisenbergEvol H hH H = H := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  change unitaryEvol H * H * unitaryEvol (-H) = H
  have hcomm : Commute (unitaryEvol H) H := by
    unfold unitaryEvol holoEvol
    rw [neg_neg]
    exact ((Commute.refl H).smul_left Complex.I).exp_left
  rw [hcomm.eq, mul_assoc, unitaryEvol_mul_neg, mul_one]

/-- The inverse of `heisenbergEvol H hH` is `heisenbergEvol (-H) hH.neg`. -/
theorem heisenbergEvol_symm (T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    (heisenbergEvol H hH).symm (T H) = heisenbergEvol (-H) hH.neg (T H) := by
  change unitaryEvol (-H) * T H * unitaryEvol H = unitaryEvol (-H) * T H * unitaryEvol (-(-H))
  rw [neg_neg]

/-- Covariance of `heisenbergEvol` under any unital `*-endomorphism` `Φ`. -/
theorem heisenbergEvol_starAlgHom (Φ : B.Alg →⋆ₐ[ℂ] B.Alg) (T : B.Alg →L[ℂ] B.Alg)
    {H : B.Alg} (hH : IsSelfAdjoint H) :
    Φ (heisenbergEvol H hH (T H)) =
      heisenbergEvol (Φ H) (hH.map Φ) (Φ (T H)) := by
  change Φ (unitaryEvol H * T H * unitaryEvol (-H)) =
    unitaryEvol (Φ H) * Φ (T H) * unitaryEvol (-Φ H)
  rw [map_mul, map_mul, unitaryEvol_starAlgHom, unitaryEvol_starAlgHom, map_neg]

/-- Composition of Heisenberg conjugation for commuting generators `S H` and `T H`. -/
theorem heisenbergConj_add_of_commute (S T E : B.Alg →L[ℂ] B.Alg) {H : B.Alg}
    (hcomm : Commute (S H) (T H)) :
    ((leftMulCLM (unitaryEvol (S H + T H))).comp (rightMulCLM (unitaryEvol (-(S H + T H)))))
        (E H) =
      ((leftMulCLM (unitaryEvol (S H))).comp (rightMulCLM (unitaryEvol (-S H))))
        (((leftMulCLM (unitaryEvol (T H))).comp (rightMulCLM (unitaryEvol (-T H)))) (E H)) := by
  have h1 : unitaryEvol (S H + T H) = unitaryEvol (S H) * unitaryEvol (T H) :=
    unitaryEvol_add_of_commute S T hcomm
  have h2 : unitaryEvol (-(S H + T H)) = unitaryEvol (-T H) * unitaryEvol (-S H) := by
    rw [neg_add, add_comm]
    have h := unitaryEvol_add_of_commute (-T) (-S) (H := H) hcomm.symm.neg_left.neg_right
    simpa only [neg_apply] using h
  change unitaryEvol (S H + T H) * (E H * unitaryEvol (-(S H + T H))) =
    unitaryEvol (S H) * (unitaryEvol (T H) * (E H * unitaryEvol (-T H)) * unitaryEvol (-S H))
  rw [h1, h2]
  simp only [mul_assoc]

/-- Heisenberg evolution preserves inner `*-derivations`. -/
theorem heisenbergEvol_innerDeriv (S T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    heisenbergEvol H hH (innerDeriv (S H) (T H)) =
      innerDeriv (heisenbergEvol H hH (S H)) (heisenbergEvol H hH (T H)) :=
  congrArg (fun L : B.Alg →ₗ[ℂ] B.Alg ↦ L (T H))
    (innerDeriv_starAlgHom (heisenbergEvol H hH).toStarAlgHom (S H))

/-- Every unitary evolution operator has unit modulus `opAbs (unitaryEvol H) = 1`. -/
theorem opAbs_unitaryEvol {H : B.Alg} (hH : IsSelfAdjoint H) :
    opAbs (unitaryEvol H) = 1 :=
  (opAbs_eq_one_iff (unitaryEvol H)).mpr (star_unitaryEvol_mul_self hH)

/-- Heisenberg evolution commutes with `opSqrt` on positive elements `star (T H) * T H`. -/
theorem heisenbergEvol_opSqrt_star_mul (T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    heisenbergEvol H hH (opSqrt (star (T H) * T H)) =
      opSqrt (star (heisenbergEvol H hH (T H)) * heisenbergEvol H hH (T H)) := by
  have h := opSqrt_starAlgHom (heisenbergEvol H hH).toStarAlgHom (star_mul_self_nonneg (T H))
  change heisenbergEvol H hH (opSqrt (star (T H) * T H)) =
    opSqrt (heisenbergEvol H hH (star (T H) * T H)) at h
  rw [h, map_mul, map_star]

/-- Heisenberg evolution commutes with the operator modulus `opAbs`. -/
theorem heisenbergEvol_opAbs (T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    heisenbergEvol H hH (opAbs (T H)) = opAbs (heisenbergEvol H hH (T H)) :=
  opAbs_starAlgHom (heisenbergEvol H hH).toStarAlgHom (T H)

/-- Heisenberg evolution is isospectral
(`spectrum ℂ (heisenbergEvol H hH (T H)) = spectrum ℂ (T H)`). -/
theorem heisenbergEvol_spectrum (T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    spectrum ℂ (heisenbergEvol H hH (T H)) = spectrum ℂ (T H) := by
  ext μ
  have hunit : IsUnit (algebraMap ℂ B.Alg μ - heisenbergEvol H hH (T H)) ↔
      IsUnit (algebraMap ℂ B.Alg μ - T H) := by
    have hmap : heisenbergEvol H hH (algebraMap ℂ B.Alg μ - T H) =
        algebraMap ℂ B.Alg μ - heisenbergEvol H hH (T H) := by
      rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one]
    constructor
    · intro hu
      rw [← hmap] at hu
      have hback : IsUnit ((heisenbergEvol H hH).symm
          (heisenbergEvol H hH (algebraMap ℂ B.Alg μ - T H))) :=
        hu.map (heisenbergEvol H hH).symm.toRingHom
      rwa [(heisenbergEvol H hH).symm_apply_apply] at hback
    · intro hu
      rw [← hmap]
      exact hu.map (heisenbergEvol H hH).toRingHom
  simp only [spectrum.mem_iff, hunit]

/-- For any involutive `*-automorphism` `Φ`, Heisenberg evolution preserves spectral reflection
symmetry of `Φ`-odd elements `T H - Φ (T H)`. -/
theorem heisenbergEvol_spectrum_neg_eq {Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg} (hinv : Φ.symm = Φ)
    (T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    spectrum ℂ (-(heisenbergEvol H hH (T H - Φ (T H)))) =
      spectrum ℂ (heisenbergEvol H hH (T H - Φ (T H))) := by
  let U : B.Alg →L[ℂ] B.Alg := T - (starAlgHomCLM Φ.toStarAlgHom).comp T
  have hU : U H = T H - Φ (T H) := rfl
  have hneg : (-U) H = -(T H - Φ (T H)) := rfl
  rw [← map_neg (heisenbergEvol H hH), ← hneg, heisenbergEvol_spectrum (-U) hH,
    ← hU, heisenbergEvol_spectrum U hH, hneg, hU]
  exact spectrum_neg_eq_of_map_neg hinv (T H)

/-- Heisenberg-picture conjugation `U ∘ E ∘ U⁻¹` of a linear operator `E` by `unitaryEvol H`. -/
noncomputable def heisenbergConj (H : B.Alg) (E : B.Alg →L[ℂ] B.Alg) :
    B.Alg →L[ℂ] B.Alg :=
  ((leftMulCLM (unitaryEvol H)).comp (rightMulCLM (unitaryEvol (-H)))).comp
    (E.comp ((leftMulCLM (unitaryEvol (-H))).comp (rightMulCLM (unitaryEvol H))))

/-- `heisenbergConj H E` intertwines `E` with the Heisenberg automorphism `heisenbergEvol H hH`. -/
theorem heisenbergConj_intertwine (E : B.Alg →L[ℂ] B.Alg) {H : B.Alg}
    (hH : IsSelfAdjoint H) :
    (heisenbergConj H E).comp (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom) =
      (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom).comp E := by
  ext y
  change unitaryEvol H * (E (unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) *
    unitaryEvol H)) * unitaryEvol (-H)) = unitaryEvol H * E y * unitaryEvol (-H)
  have hy : unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H) = y := by
    calc unitaryEvol (-H) * ((unitaryEvol H * y * unitaryEvol (-H)) * unitaryEvol H)
        = (unitaryEvol (-H) * unitaryEvol H) * y * (unitaryEvol (-H) * unitaryEvol H) := by
          simp only [mul_assoc]
      _ = y := by rw [unitaryEvol_neg_mul, one_mul, mul_one]
  rw [hy, mul_assoc]

/-- Heisenberg-picture covariance of `opDispersion` for any linear channel `E`. -/
theorem heisenbergEvol_opDispersion (E T : B.Alg →L[ℂ] B.Alg) {H : B.Alg} (hH : IsSelfAdjoint H) :
    opDispersion (heisenbergConj H E) (heisenbergEvol H hH (T H)) =
      heisenbergEvol H hH (opDispersion E (T H)) :=
  opDispersion_starAlgHom (heisenbergConj_intertwine E hH) (T H)

/-- Heisenberg-picture Robertson-Schrödinger commutator uncertainty for any `*-preserving`
idempotent Kadison-Schwarz projection `E` and `*-preserving` `T` with `E ∘ T ∘ (1 - E) = 0`. -/
theorem heisenbergEvol_uncertainty {E T : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (hEstar : IsStarPreserving E) (hKS : IsKadisonSchwarz E)
    (hTstar : IsStarPreserving T) (hET : E.comp (T.comp (1 - E)) = 0)
    {H : B.Alg} (hH : IsSelfAdjoint H) :
    (0 : B.Alg) ≤
      opDispersion (heisenbergConj H E) (heisenbergEvol H hH ((1 - E) H)) +
        opDispersion (heisenbergConj H E)
          (heisenbergConj H T (heisenbergEvol H hH ((1 - E) H))) +
        Complex.I • heisenbergConj H E
          (adOp (heisenbergEvol H hH ((1 - E) H))
            (heisenbergConj H T (heisenbergEvol H hH ((1 - E) H)))) := by
  have hbase := opDispersion_commutator_uncertainty hE hEstar hKS hTstar hET hH
  have hpos : ∀ a : B.Alg, (0 : B.Alg) ≤ a → (0 : B.Alg) ≤ heisenbergEvol H hH a := fun a ha ↦ by
    have hsq : star (opSqrt a) * opSqrt a = a := opSqrt_mul_self ha
    rw [← hsq, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hU := hpos _ hbase
  have hT_eq : heisenbergConj H T (heisenbergEvol H hH ((1 - E) H)) =
      heisenbergEvol H hH (T ((1 - E) H)) :=
    congrArg (fun L : B.Alg →L[ℂ] B.Alg ↦ L ((1 - E) H)) (heisenbergConj_intertwine T hH)
  have hd1 := heisenbergEvol_opDispersion E (1 - E) hH
  have hd2 := heisenbergEvol_opDispersion E (T.comp (1 - E)) hH
  have had : heisenbergConj H E
      (adOp (heisenbergEvol H hH ((1 - E) H)) (heisenbergEvol H hH (T ((1 - E) H)))) =
      heisenbergEvol H hH (E (adOp ((1 - E) H) (T ((1 - E) H)))) := by
    have hcomm : adOp (heisenbergEvol H hH ((1 - E) H)) (heisenbergEvol H hH (T ((1 - E) H))) =
        heisenbergEvol H hH (adOp ((1 - E) H) (T ((1 - E) H))) := by
      change heisenbergEvol H hH ((1 - E) H) * heisenbergEvol H hH (T ((1 - E) H)) -
          heisenbergEvol H hH (T ((1 - E) H)) * heisenbergEvol H hH ((1 - E) H) =
        heisenbergEvol H hH (((1 - E) H) * T ((1 - E) H) - T ((1 - E) H) * ((1 - E) H))
      rw [map_sub, map_mul, map_mul]
    rw [hcomm]
    exact congrArg (fun L : B.Alg →L[ℂ] B.Alg ↦ L (adOp ((1 - E) H) (T ((1 - E) H))))
      (heisenbergConj_intertwine E hH)
  change opDispersion (heisenbergConj H E) (heisenbergEvol H hH (T ((1 - E) H))) =
    heisenbergEvol H hH (opDispersion E (T ((1 - E) H))) at hd2
  rw [map_add, map_add, map_smul] at hU
  rw [hT_eq, hd1, hd2, had]
  exact hU

/-- Heisenberg evolution preserves the normality criterion
`innerDeriv (symGenOf y) (fluxGenOf y) = 0 ↔ y * star y = star y * y`. -/
theorem innerDeriv_symGenOf_fluxGenOf_heisenbergEvol_iff (T : B.Alg →L[ℂ] B.Alg)
    {H : B.Alg} (hH : IsSelfAdjoint H) :
    innerDeriv (symGenOf (heisenbergEvol H hH (T H)))
        (fluxGenOf (heisenbergEvol H hH (T H))) = 0 ↔
      T H * star (T H) = star (T H) * T H := by
  rw [B.innerDeriv_symGenOf_fluxGenOf_eq_zero_iff (heisenbergEvol H hH (T H))]
  rw [← map_star (heisenbergEvol H hH), ← map_mul (heisenbergEvol H hH),
    ← map_mul (heisenbergEvol H hH)]
  exact (heisenbergEvol H hH).injective.eq_iff

end QuantumMechanics

section ThermalUnitaryBridge

variable {B : BoundedSystem.{u}}

private theorem markovSemigroup_leftMulCLM (A : B.Alg) :
    markovSemigroup (leftMulCLM A) = leftMulCLM (holoEvol (-A)) := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  have hpow : ∀ n : ℕ, (leftMulCLM A) ^ n = leftMulCLM (A ^ n) := fun n ↦ by
    induction n with
    | zero => ext x; simp [leftMulCLM]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext x
      change A ^ k * (A * x) = A ^ k * A * x
      rw [mul_assoc]
  ext x
  unfold markovSemigroup holoEvol
  rw [neg_neg, NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsL : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • ((leftMulCLM A) ^ n)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℂ) (leftMulCLM A)
  have hsA : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (A ^ n)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
  have hevalL : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((leftMulCLM A) ^ n)) x =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • ((leftMulCLM A) ^ n)) x :=
    ((ContinuousLinearMap.apply ℂ B.Alg x).hasSum hsL.hasSum).tsum_eq.symm
  have hevalR : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (A ^ n)) * x =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • (A ^ n)) * x :=
    ((rightMulCLM x).hasSum hsA.hasSum).tsum_eq.symm
  change (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((leftMulCLM A) ^ n)) x =
    (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (A ^ n)) * x
  rw [hevalL, hevalR]
  congr 1
  ext n
  rw [hpow n]
  change ((n.factorial : ℂ)⁻¹) • (A ^ n * x) = (((n.factorial : ℂ)⁻¹) • (A ^ n)) * x
  rw [smul_mul_assoc]

private theorem markovSemigroup_neg_rightMulCLM (A : B.Alg) :
    markovSemigroup (-rightMulCLM A) = rightMulCLM (holoEvol A) := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  have hpow : ∀ n : ℕ, (-rightMulCLM A) ^ n = rightMulCLM ((-A) ^ n) := fun n ↦ by
    induction n with
    | zero => ext x; simp [rightMulCLM]
    | succ k ih =>
      rw [pow_succ', pow_succ, ih]
      ext x
      change -(x * (-A) ^ k * A) = x * ((-A) ^ k * (-A))
      rw [mul_neg, mul_neg, mul_assoc]
  ext x
  unfold markovSemigroup holoEvol
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsL : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • ((-rightMulCLM A) ^ n)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℂ) (-rightMulCLM A)
  have hsA : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • ((-A) ^ n)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) (-A)
  have hevalL : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((-rightMulCLM A) ^ n)) x =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • ((-rightMulCLM A) ^ n)) x :=
    ((ContinuousLinearMap.apply ℂ B.Alg x).hasSum hsL.hasSum).tsum_eq.symm
  have hevalR : x * (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((-A) ^ n)) =
      ∑' n : ℕ, x * (((n.factorial : ℂ)⁻¹) • ((-A) ^ n)) :=
    ((leftMulCLM x).hasSum hsA.hasSum).tsum_eq.symm
  change (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((-rightMulCLM A) ^ n)) x =
    x * (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((-A) ^ n))
  rw [hevalL, hevalR]
  congr 1
  ext n
  rw [hpow n]
  change ((n.factorial : ℂ)⁻¹) • (x * (-A) ^ n) = x * (((n.factorial : ℂ)⁻¹) • ((-A) ^ n))
  rw [mul_smul_comm]

/-- The Markov semigroup generated by the adjoint derivation `adOp A` is two-sided holomorphic
conjugation `x ↦ holoEvol (-A) * x * holoEvol A`. -/
theorem markovSemigroup_adOp_eq_holoEvol_conj (A : B.Alg) :
    markovSemigroup (adOp A) = (leftMulCLM (holoEvol (-A))).comp (rightMulCLM (holoEvol A)) := by
  have hsplit : adOp A = leftMulCLM A + (-rightMulCLM A) := by
    ext x
    change A * x - x * A = A * x + -(x * A)
    rw [sub_eq_add_neg]
  have hcomm : (leftMulCLM A).comp (-rightMulCLM A) = (-rightMulCLM A).comp (leftMulCLM A) := by
    ext x
    change A * -(x * A) = -(A * x * A)
    rw [mul_neg, mul_assoc]
  ext x
  rw [markovSemigroup_add hsplit hcomm x, markovSemigroup_leftMulCLM,
    markovSemigroup_neg_rightMulCLM]
  rfl

/-- The Markov semigroup of the Liouvillian `adOp (Complex.I • H)` coincides identically with the
unitary Heisenberg automorphism `heisenbergEvol H hH`. -/
theorem markovSemigroup_adOp_I_eq_heisenbergEvol {H : B.Alg} (hH : IsSelfAdjoint H) :
    markovSemigroup (adOp (Complex.I • H)) =
      starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom := by
  rw [markovSemigroup_adOp_eq_holoEvol_conj]
  ext x
  change holoEvol (-(Complex.I • H)) * (x * holoEvol (Complex.I • H)) =
    unitaryEvol H * x * unitaryEvol (-H)
  unfold unitaryEvol
  rw [smul_neg, neg_neg, mul_assoc]

/-- For commuting generators `S H` and `T H`, `markovSemigroup (adOp (-(S H) + Complex.I • T H))`
factors into imaginary-time conjugation `markovSemigroup (adOp (-(S H)))` and the Liouvillian
semigroup `markovSemigroup (adOp (Complex.I • T H))`. -/
theorem markovSemigroup_adOp_kms_factor (S T : B.Alg →L[ℂ] B.Alg) {H : B.Alg}
    (hcomm : Commute (S H) (T H)) :
    markovSemigroup (adOp (-(S H) + Complex.I • T H)) =
      (markovSemigroup (adOp (-(S H)))).comp (markovSemigroup (adOp (Complex.I • T H))) := by
  have hsplit : adOp (-(S H) + Complex.I • T H) = adOp (-(S H)) + adOp (Complex.I • T H) := by
    ext x
    change (-(S H) + Complex.I • T H) * x - x * (-(S H) + Complex.I • T H) =
      (-(S H) * x - x * -(S H)) + (Complex.I • T H * x - x * (Complex.I • T H))
    rw [add_mul, mul_add]
    abel
  have hcomm_ad : (adOp (-(S H))).comp (adOp (Complex.I • T H)) =
      (adOp (Complex.I • T H)).comp (adOp (-(S H))) := by
    ext x
    change -(S H) * (Complex.I • T H * x - x * (Complex.I • T H)) -
        (Complex.I • T H * x - x * (Complex.I • T H)) * -(S H) =
      Complex.I • T H * (-(S H) * x - x * -(S H)) -
        (-(S H) * x - x * -(S H)) * (Complex.I • T H)
    have hST : S H * T H = T H * S H := hcomm.eq
    simp only [mul_sub, sub_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_neg, ← mul_assoc]
    rw [hST]
    simp only [mul_assoc, hST]
    abel
  ext x
  rw [markovSemigroup_add hsplit hcomm_ad x]
  rfl

/-- Left multiplication is similarity-twisted by `holoEvol (T A)` while right multiplication is
unchanged. -/
theorem doobSim_adOp_holoEvol (T : B.Alg →L[ℂ] B.Alg) (A : B.Alg) :
    doobSim (adOp A) (holoEvol (T A)) =
      leftMulCLM (holoEvol (-T A) * A * holoEvol (T A)) - rightMulCLM A := by
  ext x
  change Ring.inverse (holoEvol (T A)) * (A * (holoEvol (T A) * x) - (holoEvol (T A) * x) * A) =
    holoEvol (-T A) * A * holoEvol (T A) * x - x * A
  rw [ringInverse_holoEvol, mul_sub]
  simp only [← mul_assoc, holoEvol_neg_mul, one_mul]

/-- Any commuting thermal exponential `holoEvol (T A)` leaves `adOp A` invariant under `doobSim`. -/
theorem doobSim_adOp_holoEvol_of_commute (T : B.Alg →L[ℂ] B.Alg) {A : B.Alg}
    (hcomm : Commute (T A) A) :
    doobSim (adOp A) (holoEvol (T A)) = adOp A := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  have hcomm_exp : Commute (holoEvol (-T A)) A := by
    unfold holoEvol
    rw [neg_neg]
    exact hcomm.exp_left
  rw [doobSim_adOp_holoEvol, hcomm_exp.eq, mul_assoc, holoEvol_neg_mul, mul_one]
  rfl

/-- The thermal Doob `h`-transform of unitary Heisenberg evolution is the Markov semigroup of the
thermally twisted Liouvillian. -/
theorem doobSim_heisenbergEvol_holoEvol (T : B.Alg →L[ℂ] B.Alg) {H : B.Alg}
    (hH : IsSelfAdjoint H) :
    doobSim (starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom) (holoEvol (T H)) =
      markovSemigroup
        (leftMulCLM (holoEvol (-T H) * (Complex.I • H) * holoEvol (T H)) -
          rightMulCLM (Complex.I • H)) := by
  rw [← markovSemigroup_adOp_I_eq_heisenbergEvol hH, markovSemigroup_doobSim]
  congr 1
  ext x
  change Ring.inverse (holoEvol (T H)) *
      ((Complex.I • H) * (holoEvol (T H) * x) - (holoEvol (T H) * x) * (Complex.I • H)) =
    holoEvol (-T H) * (Complex.I • H) * holoEvol (T H) * x - x * (Complex.I • H)
  rw [ringInverse_holoEvol, mul_sub]
  simp only [← mul_assoc, holoEvol_neg_mul, one_mul]

/-- The resolvent of an inner derivation `adOp A` fixes its own generator `A` on `S A`. -/
theorem markovResolvent_adOp_self {S Sinv : B.Alg →L[ℂ] B.Alg} {A : B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp (adOp A)‖ < 1) :
    markovResolvent S (adOp A) (S A) = A := by
  have hleft := (markovResolvent_spec_of_norm_lt hSL hSR hL).1
  have hA0 : adOp A A = 0 := by
    change A * A - A * A = 0
    exact sub_self _
  have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T A) hleft
  change markovResolvent S (adOp A) (S A - adOp A A) = A at h1
  rwa [hA0, sub_zero] at h1

/-- Thermal Doob similarity intertwining for the resolvent of an inner derivation `adOp A`. -/
theorem markovResolvent_adOp_doobSim {S Sinv : B.Alg →L[ℂ] B.Alg} (T : B.Alg →L[ℂ] B.Alg)
    {A : B.Alg} (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp (adOp A)‖ < 1) :
    doobSim (markovResolvent S (adOp A)) (holoEvol (T A)) =
      markovResolvent (doobSim S (holoEvol (T A)))
        (leftMulCLM (holoEvol (-T A) * A * holoEvol (T A)) - rightMulCLM A) := by
  rw [markovResolvent_doobSim hSL hSR hL (T A), doobSim_adOp_holoEvol]

/-- Every Bernstein-subordinated inner derivation `levySubordGen S (adOp A)` annihilates its
generator `A`. -/
theorem levySubordGen_adOp_self {S Sinv : B.Alg →L[ℂ] B.Alg} {A : B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp (adOp A)‖ < 1) :
    levySubordGen S (adOp A) A = 0 := by
  change adOp A (markovResolvent S (adOp A) (S A)) = 0
  rw [markovResolvent_adOp_self hSL hSR hL]
  change A * A - A * A = 0
  exact sub_self _

/-- Heisenberg conjugation fixes its own inner derivation `adOp H`. -/
theorem heisenbergConj_adOp_self (H : B.Alg) :
    heisenbergConj H (adOp H) = adOp H := by
  let _ : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
  have hcomm : Commute (unitaryEvol H) H := by
    unfold unitaryEvol holoEvol
    rw [neg_neg]
    exact ((Commute.refl H).smul_left Complex.I).exp_left
  have hfix : unitaryEvol H * H * unitaryEvol (-H) = H := by
    rw [hcomm.eq, mul_assoc, unitaryEvol_mul_neg, mul_one]
  have hfix' : unitaryEvol H * (H * unitaryEvol (-H)) = H := by simpa [mul_assoc] using hfix
  ext x
  change unitaryEvol H *
      ((H * (unitaryEvol (-H) * (x * unitaryEvol H)) -
        (unitaryEvol (-H) * (x * unitaryEvol H)) * H) * unitaryEvol (-H)) =
    H * x - x * H
  rw [← mul_assoc, mul_sub, sub_mul]
  have h1 : unitaryEvol H * (H * (unitaryEvol (-H) * (x * unitaryEvol H))) *
      unitaryEvol (-H) = H * x := by
    calc unitaryEvol H * (H * (unitaryEvol (-H) * (x * unitaryEvol H))) *
          unitaryEvol (-H)
        = (unitaryEvol H * H * unitaryEvol (-H)) *
            (x * (unitaryEvol H * unitaryEvol (-H))) := by simp only [mul_assoc]
      _ = H * x := by rw [hfix, unitaryEvol_mul_neg, mul_one]
  have h2 : unitaryEvol H * ((unitaryEvol (-H) * (x * unitaryEvol H)) * H) *
      unitaryEvol (-H) = x * H := by
    calc unitaryEvol H * ((unitaryEvol (-H) * (x * unitaryEvol H)) * H) *
          unitaryEvol (-H)
        = ((unitaryEvol H * unitaryEvol (-H)) * x) *
            (unitaryEvol H * (H * unitaryEvol (-H))) := by simp only [mul_assoc]
      _ = x * H := by rw [unitaryEvol_mul_neg, one_mul, hfix']
  rw [h1, h2]

private theorem heisenbergConj_comp (H : B.Alg) (A C : B.Alg →L[ℂ] B.Alg) :
    (heisenbergConj H A).comp (heisenbergConj H C) = heisenbergConj H (A.comp C) := by
  ext x
  change unitaryEvol H * (A (unitaryEvol (-H) * ((unitaryEvol H *
      (C (unitaryEvol (-H) * (x * unitaryEvol H)) * unitaryEvol (-H))) * unitaryEvol H)) *
      unitaryEvol (-H)) =
    unitaryEvol H * (A (C (unitaryEvol (-H) * (x * unitaryEvol H))) * unitaryEvol (-H))
  have hmid : unitaryEvol (-H) * ((unitaryEvol H *
      (C (unitaryEvol (-H) * (x * unitaryEvol H)) * unitaryEvol (-H))) * unitaryEvol H) =
      C (unitaryEvol (-H) * (x * unitaryEvol H)) := by
    calc unitaryEvol (-H) * ((unitaryEvol H *
          (C (unitaryEvol (-H) * (x * unitaryEvol H)) * unitaryEvol (-H))) * unitaryEvol H)
        = (unitaryEvol (-H) * unitaryEvol H) * C (unitaryEvol (-H) * (x * unitaryEvol H)) *
            (unitaryEvol (-H) * unitaryEvol H) := by simp only [mul_assoc]
      _ = C (unitaryEvol (-H) * (x * unitaryEvol H)) := by
          rw [unitaryEvol_neg_mul, one_mul, mul_one]
  rw [hmid]

private theorem heisenbergConj_one (H : B.Alg) :
    heisenbergConj H (1 : B.Alg →L[ℂ] B.Alg) = 1 := by
  ext x
  change unitaryEvol H * ((unitaryEvol (-H) * (x * unitaryEvol H)) * unitaryEvol (-H)) = x
  calc unitaryEvol H * ((unitaryEvol (-H) * (x * unitaryEvol H)) * unitaryEvol (-H))
      = (unitaryEvol H * unitaryEvol (-H)) * x * (unitaryEvol H * unitaryEvol (-H)) := by
        simp only [mul_assoc]
    _ = x := by rw [unitaryEvol_mul_neg, one_mul, mul_one]

private theorem heisenbergConj_sub (H : B.Alg) (A C : B.Alg →L[ℂ] B.Alg) :
    heisenbergConj H (A - C) = heisenbergConj H A - heisenbergConj H C := by
  ext x
  change unitaryEvol H * ((A (unitaryEvol (-H) * (x * unitaryEvol H)) -
      C (unitaryEvol (-H) * (x * unitaryEvol H))) * unitaryEvol (-H)) =
    unitaryEvol H * (A (unitaryEvol (-H) * (x * unitaryEvol H)) * unitaryEvol (-H)) -
      unitaryEvol H * (C (unitaryEvol (-H) * (x * unitaryEvol H)) * unitaryEvol (-H))
  rw [sub_mul, mul_sub]

/-- Heisenberg-picture covariance of `markovResolvent` under `heisenbergConj H`. -/
theorem markovResolvent_heisenbergConj {S Sinv L : B.Alg →L[ℂ] B.Alg} {H : B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1) (hL : ‖Sinv.comp L‖ < 1) :
    heisenbergConj H (markovResolvent S L) =
      markovResolvent (heisenbergConj H S) (heisenbergConj H L) := by
  rcases markovResolvent_spec_of_norm_lt hSL hSR hL with ⟨hRL, hRR, _⟩
  have h1 : (heisenbergConj H S - heisenbergConj H L).comp
      (heisenbergConj H (markovResolvent S L)) = 1 := by
    rw [← heisenbergConj_sub, heisenbergConj_comp, hRR, heisenbergConj_one]
  have h2 : (heisenbergConj H (markovResolvent S L)).comp
      (heisenbergConj H S - heisenbergConj H L) = 1 := by
    rw [← heisenbergConj_sub, heisenbergConj_comp, hRL, heisenbergConj_one]
  unfold markovResolvent
  exact (Ring.inverse_unit
    ⟨heisenbergConj H S - heisenbergConj H L, heisenbergConj H (markovResolvent S L), h1, h2⟩).symm

/-- Heisenberg-picture covariance of the inner-derivation resolvent
`markovResolvent S (adOp H)`. -/
theorem markovResolvent_adOp_heisenbergConj {S Sinv : B.Alg →L[ℂ] B.Alg} {H : B.Alg}
    (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp (adOp H)‖ < 1) :
    heisenbergConj H (markovResolvent S (adOp H)) =
      markovResolvent (heisenbergConj H S) (adOp H) := by
  rw [markovResolvent_heisenbergConj hSL hSR hL, heisenbergConj_adOp_self]

/-- Heisenberg-picture covariance of Schur-complement reduction `schurProj`. -/
theorem schurProj_heisenbergConj (E L Dinv : B.Alg →L[ℂ] B.Alg) (H : B.Alg) :
    heisenbergConj H (schurProj E L Dinv) =
      schurProj (heisenbergConj H E) (heisenbergConj H L) (heisenbergConj H Dinv) := by
  have h1E : (1 : B.Alg →L[ℂ] B.Alg) - heisenbergConj H E = heisenbergConj H (1 - E) := by
    rw [heisenbergConj_sub, heisenbergConj_one]
  unfold schurProj
  rw [heisenbergConj_sub, h1E]
  simp only [heisenbergConj_comp]

private theorem heisenbergConj_markovSemigroup (H : B.Alg) (L : B.Alg →L[ℂ] B.Alg) :
    heisenbergConj H (markovSemigroup L) = markovSemigroup (heisenbergConj H L) := by
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  let uL : B.Alg →L[ℂ] B.Alg :=
    (leftMulCLM (unitaryEvol H)).comp (rightMulCLM (unitaryEvol (-H)))
  let uR : B.Alg →L[ℂ] B.Alg :=
    (leftMulCLM (unitaryEvol (-H))).comp (rightMulCLM (unitaryEvol H))
  have hLR : uL * uR = 1 := by
    ext x
    change unitaryEvol H * (unitaryEvol (-H) * (x * unitaryEvol H) * unitaryEvol (-H)) = x
    simp only [mul_assoc, unitaryEvol_mul_neg, mul_one]
    rw [← mul_assoc, unitaryEvol_mul_neg, one_mul]
  have hRL : uR * uL = 1 := by
    ext x
    change unitaryEvol (-H) * (unitaryEvol H * (x * unitaryEvol (-H)) * unitaryEvol H) = x
    simp only [mul_assoc, unitaryEvol_neg_mul, mul_one]
    rw [← mul_assoc, unitaryEvol_neg_mul, one_mul]
  let e : (B.Alg →L[ℂ] B.Alg)ˣ := ⟨uL, uR, hLR, hRL⟩
  have hconj := NormedSpace.exp_units_conj e L
  unfold markovSemigroup heisenbergConj
  change (e : B.Alg →L[ℂ] B.Alg) * (NormedSpace.exp L * (e⁻¹ : (B.Alg →L[ℂ] B.Alg)ˣ)) =
    NormedSpace.exp ((e : B.Alg →L[ℂ] B.Alg) * (L * (e⁻¹ : (B.Alg →L[ℂ] B.Alg)ˣ)))
  simpa only [mul_assoc] using hconj.symm

private theorem markovSemigroup_fix_of_annihilate {L : B.Alg →L[ℂ] B.Alg} {a : B.Alg}
    (ha : L a = 0) :
    markovSemigroup L a = a := by
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  unfold markovSemigroup
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hs : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (L ^ n)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) L
  have heval : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (L ^ n)) a =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • (L ^ n)) a :=
    ((ContinuousLinearMap.apply ℂ B.Alg a).hasSum hs.hasSum).tsum_eq.symm
  rw [heval]
  have hterm : ∀ n : ℕ, (((n.factorial : ℂ)⁻¹) • (L ^ n)) a =
      if n = 0 then a else 0 := fun n ↦ by
    cases n with
    | zero => simp
    | succ k =>
      have hpow : (L ^ (k + 1)) a = 0 := by
        rw [pow_succ]
        change (L ^ k) (L a) = 0
        rw [ha, map_zero]
      simp [hpow]
  simp_rw [hterm]
  simp [tsum_ite_eq]

/-- Unitality, conservation of its own generator `A`, thermal Doob similarity covariance, and
Heisenberg conjugation covariance. -/
theorem levySubordSemigroup_adOp_spec {S Sinv : B.Alg →L[ℂ] B.Alg} (T : B.Alg →L[ℂ] B.Alg)
    {A : B.Alg} (hSL : Sinv.comp S = 1) (hSR : S.comp Sinv = 1)
    (hL : ‖Sinv.comp (adOp A)‖ < 1) :
    levySubordSemigroup S (adOp A) 1 = 1 ∧
    levySubordSemigroup S (adOp A) A = A ∧
    doobSim (levySubordSemigroup S (adOp A)) (holoEvol (T A)) =
      levySubordSemigroup (doobSim S (holoEvol (T A)))
        (leftMulCLM (holoEvol (-T A) * A * holoEvol (T A)) - rightMulCLM A) ∧
    heisenbergConj A (levySubordSemigroup S (adOp A)) =
      levySubordSemigroup (heisenbergConj A S) (adOp A) := by
  have hcons : adOp A 1 = 0 := by
    change A * 1 - 1 * A = 0
    rw [mul_one, one_mul, sub_self]
  refine ⟨levySubordSemigroup_one hSL hSR hL hcons,
    markovSemigroup_fix_of_annihilate (levySubordGen_adOp_self hSL hSR hL), ?_, ?_⟩
  · rw [levySubordSemigroup_doobSim hSL hSR hL (T A), doobSim_adOp_holoEvol]
  · unfold levySubordSemigroup levySubordGen
    rw [heisenbergConj_markovSemigroup, ← heisenbergConj_comp, ← heisenbergConj_comp,
      markovResolvent_adOp_heisenbergConj hSL hSR hL, heisenbergConj_adOp_self]

/-- The one-sided Schrödinger semigroup `markovSemigroup (leftMulCLM (Complex.I • H))` coincides
with left multiplication by `unitaryEvol H`. -/
theorem markovSemigroup_leftMulCLM_I_eq_unitaryEvol (H : B.Alg) :
    markovSemigroup (leftMulCLM (Complex.I • H)) = leftMulCLM (unitaryEvol H) := by
  rw [markovSemigroup_leftMulCLM]
  rfl

/-- The two-sided Heisenberg semigroup `markovSemigroup (adOp A)` coincides with the composition of
the left and right one-sided Schrödinger propagators. -/
theorem markovSemigroup_adOp_eq_left_right_schrodinger (A : B.Alg) :
    markovSemigroup (adOp A) =
      (markovSemigroup (leftMulCLM A)).comp (markovSemigroup (-rightMulCLM A)) := by
  rw [markovSemigroup_adOp_eq_holoEvol_conj, markovSemigroup_leftMulCLM,
    markovSemigroup_neg_rightMulCLM]

private theorem levySubordGen_leftMulCLM_holoEvol_eq (S : B.Alg →L[ℂ] B.Alg) {A : B.Alg}
    (hL : ‖(leftMulCLM (holoEvol (-S A))).comp (leftMulCLM A)‖ < 1) :
    (holoEvol (S A) - A) * markovResolvent (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1 = 1 ∧
    markovResolvent (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1 * (holoEvol (S A) - A) = 1 ∧
    levySubordGen (leftMulCLM (holoEvol (S A))) (leftMulCLM A) =
      leftMulCLM (A * markovResolvent (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1 *
        holoEvol (S A)) := by
  let S₁ : B.Alg →L[ℂ] B.Alg := leftMulCLM (holoEvol (S A))
  let S₁inv : B.Alg →L[ℂ] B.Alg := leftMulCLM (holoEvol (-S A))
  have hSL : S₁inv.comp S₁ = 1 := by
    ext x
    change holoEvol (-S A) * (holoEvol (S A) * x) = x
    rw [← mul_assoc, holoEvol_neg_mul, one_mul]
  have hSR : S₁.comp S₁inv = 1 := by
    ext x
    change holoEvol (S A) * (holoEvol (-S A) * x) = x
    rw [← mul_assoc, holoEvol_mul_neg, one_mul]
  rcases markovResolvent_spec_of_norm_lt hSL hSR hL with ⟨hRL, hRR, _⟩
  let r : B.Alg := markovResolvent S₁ (leftMulCLM A) 1
  have hResEq : markovResolvent S₁ (leftMulCLM A) = leftMulCLM r := by
    ext y
    have hsubR : (S₁ - leftMulCLM A).comp (rightMulCLM y) =
        (rightMulCLM y).comp (S₁ - leftMulCLM A) := by
      ext x
      change holoEvol (S A) * (x * y) - A * (x * y) = (holoEvol (S A) * x - A * x) * y
      rw [sub_mul, mul_assoc, mul_assoc]
    have hResR : (markovResolvent S₁ (leftMulCLM A)).comp (rightMulCLM y) =
        (rightMulCLM y).comp (markovResolvent S₁ (leftMulCLM A)) := by
      calc (markovResolvent S₁ (leftMulCLM A)).comp (rightMulCLM y)
          = ((markovResolvent S₁ (leftMulCLM A)).comp (rightMulCLM y)).comp
              ((S₁ - leftMulCLM A).comp (markovResolvent S₁ (leftMulCLM A))) := by
            rw [hRR]; ext x; rfl
        _ = (markovResolvent S₁ (leftMulCLM A)).comp
              (((rightMulCLM y).comp (S₁ - leftMulCLM A)).comp
                (markovResolvent S₁ (leftMulCLM A))) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = ((markovResolvent S₁ (leftMulCLM A)).comp (S₁ - leftMulCLM A)).comp
              ((rightMulCLM y).comp (markovResolvent S₁ (leftMulCLM A))) := by
            rw [← hsubR]; simp only [ContinuousLinearMap.comp_assoc]
        _ = (rightMulCLM y).comp (markovResolvent S₁ (leftMulCLM A)) := by
            rw [hRL]; ext x; rfl
    have h1 := congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F 1) hResR
    change markovResolvent S₁ (leftMulCLM A) (1 * y) = r * y at h1
    rwa [one_mul] at h1
  have hrR : (holoEvol (S A) - A) * r = 1 := by
    have h1 := congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F 1) hRR
    change holoEvol (S A) * r - A * r = 1 at h1
    rwa [← sub_mul] at h1
  have hrL : r * (holoEvol (S A) - A) = 1 := by
    have h1 := congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F 1) hRL
    change markovResolvent S₁ (leftMulCLM A) (holoEvol (S A) * 1 - A * 1) = 1 at h1
    rw [hResEq, mul_one, mul_one] at h1
    exact h1
  refine ⟨hrR, hrL, ?_⟩
  ext x
  change A * (markovResolvent S₁ (leftMulCLM A) (holoEvol (S A) * x)) =
    A * r * holoEvol (S A) * x
  rw [hResEq]
  change A * (r * (holoEvol (S A) * x)) = A * r * holoEvol (S A) * x
  simp only [mul_assoc]

/-- For any holomorphic clock `holoEvol (S A)`, the Bernstein-subordinated left Schrödinger
semigroup acts identically as left multiplication by its propagator `levySubordSemigroup _ _ 1`. -/
theorem levySubordSemigroup_leftMulCLM_holoEvol (S : B.Alg →L[ℂ] B.Alg) {A : B.Alg}
    (hL : ‖(leftMulCLM (holoEvol (-S A))).comp (leftMulCLM A)‖ < 1) :
    levySubordSemigroup (leftMulCLM (holoEvol (S A))) (leftMulCLM A) =
      leftMulCLM (levySubordSemigroup (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1) := by
  rcases levySubordGen_leftMulCLM_holoEvol_eq S hL with ⟨_, _, hG⟩
  unfold levySubordSemigroup
  rw [hG, markovSemigroup_leftMulCLM]
  ext x
  change holoEvol (-(A * markovResolvent (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1 *
      holoEvol (S A))) * x =
    holoEvol (-(A * markovResolvent (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1 *
      holoEvol (S A))) * 1 * x
  rw [mul_one]

/-- For any holomorphic clock `holoEvol (S A)`, the Bernstein-subordinated right Schrödinger
semigroup acts identically as right multiplication by its propagator `levySubordSemigroup _ _ 1`. -/
theorem levySubordSemigroup_neg_rightMulCLM_holoEvol (S : B.Alg →L[ℂ] B.Alg) {A : B.Alg}
    (hL : ‖(rightMulCLM (holoEvol (-S A))).comp (-rightMulCLM A)‖ < 1) :
    levySubordSemigroup (rightMulCLM (holoEvol (S A))) (-rightMulCLM A) =
      rightMulCLM (levySubordSemigroup (rightMulCLM (holoEvol (S A))) (-rightMulCLM A) 1) := by
  let S₂ : B.Alg →L[ℂ] B.Alg := rightMulCLM (holoEvol (S A))
  let S₂inv : B.Alg →L[ℂ] B.Alg := rightMulCLM (holoEvol (-S A))
  have hSL : S₂inv.comp S₂ = 1 := by
    ext x; change x * holoEvol (S A) * holoEvol (-S A) = x
    rw [mul_assoc, holoEvol_mul_neg, mul_one]
  have hSR : S₂.comp S₂inv = 1 := by
    ext x; change x * holoEvol (-S A) * holoEvol (S A) = x
    rw [mul_assoc, holoEvol_neg_mul, mul_one]
  rcases markovResolvent_spec_of_norm_lt hSL hSR hL with ⟨hRL, hRR, _⟩
  let r : B.Alg := markovResolvent S₂ (-rightMulCLM A) 1
  have hResEq : markovResolvent S₂ (-rightMulCLM A) = rightMulCLM r := by
    ext y
    have hsubL : (S₂ - -rightMulCLM A).comp (leftMulCLM y) =
        (leftMulCLM y).comp (S₂ - -rightMulCLM A) := by
      ext x
      change y * x * holoEvol (S A) - -(y * x * A) = y * (x * holoEvol (S A) - -(x * A))
      rw [mul_sub, mul_neg, mul_assoc, mul_assoc]
    have hResL : (markovResolvent S₂ (-rightMulCLM A)).comp (leftMulCLM y) =
        (leftMulCLM y).comp (markovResolvent S₂ (-rightMulCLM A)) := by
      calc (markovResolvent S₂ (-rightMulCLM A)).comp (leftMulCLM y)
          = ((markovResolvent S₂ (-rightMulCLM A)).comp (leftMulCLM y)).comp
              ((S₂ - -rightMulCLM A).comp (markovResolvent S₂ (-rightMulCLM A))) := by
            rw [hRR]; ext x; rfl
        _ = (markovResolvent S₂ (-rightMulCLM A)).comp
              (((leftMulCLM y).comp (S₂ - -rightMulCLM A)).comp
                (markovResolvent S₂ (-rightMulCLM A))) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = ((markovResolvent S₂ (-rightMulCLM A)).comp (S₂ - -rightMulCLM A)).comp
              ((leftMulCLM y).comp (markovResolvent S₂ (-rightMulCLM A))) := by
            rw [← hsubL]; simp only [ContinuousLinearMap.comp_assoc]
        _ = (leftMulCLM y).comp (markovResolvent S₂ (-rightMulCLM A)) := by
            rw [hRL]; ext x; rfl
    have h1 := congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F 1) hResL
    change markovResolvent S₂ (-rightMulCLM A) (y * 1) = y * r at h1
    rwa [mul_one] at h1
  have hG : levySubordGen S₂ (-rightMulCLM A) = -rightMulCLM (holoEvol (S A) * r * A) := by
    ext x
    change -(markovResolvent S₂ (-rightMulCLM A) (x * holoEvol (S A)) * A) =
      -(x * (holoEvol (S A) * r * A))
    rw [hResEq]
    change -(x * holoEvol (S A) * r * A) = -(x * (holoEvol (S A) * r * A))
    simp only [mul_assoc]
  unfold levySubordSemigroup
  rw [hG, markovSemigroup_neg_rightMulCLM]
  ext x
  change x * holoEvol (holoEvol (S A) * r * A) = x * (1 * holoEvol (holoEvol (S A) * r * A))
  rw [one_mul]

/-- Two-sided Bernstein-subordinated Schrödinger-Heisenberg semigroup generated by
`levySubordGen (leftMulCLM (holoEvol (S A))) (leftMulCLM A)` on the left and its star-conjugate
`levySubordGen (rightMulCLM (star (holoEvol (S A)))) (rightMulCLM (star A))` on the right. -/
noncomputable def twoSidedSubordSemigroup (S : B.Alg →L[ℂ] B.Alg) (A : B.Alg) :
    B.Alg →L[ℂ] B.Alg :=
  markovSemigroup
    (levySubordGen (leftMulCLM (holoEvol (S A))) (leftMulCLM A) +
      levySubordGen (rightMulCLM (star (holoEvol (S A)))) (rightMulCLM (star A)))

/-- For any holomorphic clock `holoEvol (S A)`, the two-sided subordinated semigroup
`twoSidedSubordSemigroup S A` coincides identically with two-sided conjugation `x ↦ P * x * star P`
by the one-sided fractional Schrödinger propagator
`P = levySubordSemigroup (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1` and its adjoint
`star P`. -/
theorem levySubordSemigroup_schrodinger_heisenberg_coincide (S : B.Alg →L[ℂ] B.Alg) {A : B.Alg}
    (hL1 : ‖(leftMulCLM (holoEvol (-S A))).comp (leftMulCLM A)‖ < 1) :
    twoSidedSubordSemigroup S A =
      (leftMulCLM (levySubordSemigroup (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1)).comp
        (rightMulCLM
          (star (levySubordSemigroup (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1))) := by
  let S₁ : B.Alg →L[ℂ] B.Alg := leftMulCLM (holoEvol (S A))
  let S₂ : B.Alg →L[ℂ] B.Alg := rightMulCLM (star (holoEvol (S A)))
  rcases levySubordGen_leftMulCLM_holoEvol_eq S hL1 with ⟨hrR, hrL, hG1⟩
  let r : B.Alg := markovResolvent S₁ (leftMulCLM A) 1
  let g : B.Alg := A * r * holoEvol (S A)
  have hRes2 : markovResolvent S₂ (rightMulCLM (star A)) = rightMulCLM (star r) := by
    have h2R : (S₂ - rightMulCLM (star A)).comp (rightMulCLM (star r)) = 1 := by
      ext x
      change x * star r * star (holoEvol (S A)) - x * star r * star A = x
      rw [mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, ← star_sub, ← star_mul, hrR, star_one,
        mul_one]
    have h2L : (rightMulCLM (star r)).comp (S₂ - rightMulCLM (star A)) = 1 := by
      ext x
      change (x * star (holoEvol (S A)) - x * star A) * star r = x
      rw [← mul_sub, mul_assoc, ← star_sub, ← star_mul, hrL, star_one, mul_one]
    unfold markovResolvent
    exact Ring.inverse_unit ⟨S₂ - rightMulCLM (star A), rightMulCLM (star r), h2R, h2L⟩
  have hG2 : levySubordGen S₂ (rightMulCLM (star A)) = -rightMulCLM (-star g) := by
    ext x
    change markovResolvent S₂ (rightMulCLM (star A)) (x * star (holoEvol (S A))) * star A =
      -(x * -star g)
    rw [hRes2]
    change x * star (holoEvol (S A)) * star r * star A = -(x * -star (A * r * holoEvol (S A)))
    rw [mul_neg, neg_neg, star_mul, star_mul, mul_assoc, mul_assoc]
  have hcomm : (levySubordGen S₁ (leftMulCLM A)).comp (levySubordGen S₂ (rightMulCLM (star A))) =
      (levySubordGen S₂ (rightMulCLM (star A))).comp (levySubordGen S₁ (leftMulCLM A)) := by
    rw [hG1, hG2]
    ext x
    change g * -(x * -star g) = -(g * x * -star g)
    simp only [mul_neg, neg_neg, mul_assoc]
  have hP1 : levySubordSemigroup S₁ (leftMulCLM A) = leftMulCLM (holoEvol (-g)) := by
    unfold levySubordSemigroup
    rw [hG1, markovSemigroup_leftMulCLM]
  have hP1_one : levySubordSemigroup S₁ (leftMulCLM A) 1 = holoEvol (-g) := by
    rw [hP1]; change holoEvol (-g) * 1 = holoEvol (-g); rw [mul_one]
  have hP2 : levySubordSemigroup S₂ (rightMulCLM (star A)) =
      rightMulCLM (star (holoEvol (-g))) := by
    unfold levySubordSemigroup
    rw [hG2, markovSemigroup_neg_rightMulCLM]
    congr 1
    unfold holoEvol
    rw [neg_neg, neg_neg, NormedSpace.star_exp]
  unfold twoSidedSubordSemigroup
  ext x
  rw [markovSemigroup_add rfl hcomm x]
  change levySubordSemigroup S₁ (leftMulCLM A) (levySubordSemigroup S₂ (rightMulCLM (star A)) x) =
    levySubordSemigroup S₁ (leftMulCLM A) 1 *
      (x * star (levySubordSemigroup S₁ (leftMulCLM A) 1))
  rw [hP1_one, hP1, hP2]
  rfl

private theorem clm_conj_ringInverse (U Uinv X : B.Alg →L[ℂ] B.Alg)
    (hUR : U.comp Uinv = 1) (hUL : Uinv.comp U = 1) (x : B.Alg) :
    U.comp ((Ring.inverse X).comp Uinv) x = Ring.inverse (U.comp (X.comp Uinv)) x := by
  let e : (B.Alg →L[ℂ] B.Alg)ˣ := ⟨U, Uinv, hUR, hUL⟩
  have hclm : U.comp ((Ring.inverse X).comp Uinv) = Ring.inverse (U.comp (X.comp Uinv)) := by
    by_cases hX : IsUnit X
    · rcases hX with ⟨u, rfl⟩
      have hu : Ring.inverse (u : B.Alg →L[ℂ] B.Alg) = (↑u⁻¹ : B.Alg →L[ℂ] B.Alg) :=
        Ring.inverse_unit u
      have heu : U.comp (((u : B.Alg →L[ℂ] B.Alg)).comp Uinv) =
          ((e * u * e⁻¹ : (B.Alg →L[ℂ] B.Alg)ˣ) : B.Alg →L[ℂ] B.Alg) := by
        change (e : B.Alg →L[ℂ] B.Alg) *
          ((u : B.Alg →L[ℂ] B.Alg) * (↑e⁻¹ : B.Alg →L[ℂ] B.Alg)) = _
        simp [mul_assoc]
      rw [hu, heu, Ring.inverse_unit]
      change (e : B.Alg →L[ℂ] B.Alg) *
          ((↑u⁻¹ : B.Alg →L[ℂ] B.Alg) * (↑e⁻¹ : B.Alg →L[ℂ] B.Alg)) =
        ((e * u * e⁻¹)⁻¹ : (B.Alg →L[ℂ] B.Alg)ˣ)
      simp [mul_assoc]
    · have hX' : ¬ IsUnit (U.comp (X.comp Uinv)) := by
        intro ⟨v, hv⟩
        apply hX
        refine ⟨e⁻¹ * v * e, ?_⟩
        change (↑e⁻¹ : B.Alg →L[ℂ] B.Alg) * (v : B.Alg →L[ℂ] B.Alg) * (e : B.Alg →L[ℂ] B.Alg) = X
        rw [hv]
        change (↑e⁻¹ : B.Alg →L[ℂ] B.Alg) *
          ((e : B.Alg →L[ℂ] B.Alg) * (X * (↑e⁻¹ : B.Alg →L[ℂ] B.Alg))) *
          (e : B.Alg →L[ℂ] B.Alg) = X
        simp [mul_assoc]
      rw [Ring.inverse_non_unit _ hX, Ring.inverse_non_unit _ hX']
      ext y; simp
  exact congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F x) hclm

/-- Conjugating the clock `S` and generator `A` by any `Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg` conjugates
`twoSidedSubordSemigroup S A` by `Φ`. -/
theorem twoSidedSubordSemigroup_starAlgEquiv (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (S : B.Alg →L[ℂ] B.Alg)
    (A : B.Alg) :
    (starAlgHomCLM Φ.toStarAlgHom).comp
        ((twoSidedSubordSemigroup S A).comp (starAlgHomCLM Φ.symm.toStarAlgHom)) =
      twoSidedSubordSemigroup
        ((starAlgHomCLM Φ.toStarAlgHom).comp (S.comp (starAlgHomCLM Φ.symm.toStarAlgHom)))
        (Φ A) := by
  let U : B.Alg →L[ℂ] B.Alg := starAlgHomCLM Φ.toStarAlgHom
  let Uinv : B.Alg →L[ℂ] B.Alg := starAlgHomCLM Φ.symm.toStarAlgHom
  have hUL : Uinv.comp U = 1 := by ext x; exact Φ.symm_apply_apply x
  have hUR : U.comp Uinv = 1 := by ext x; exact Φ.apply_symm_apply x
  have hSA : U (S (Uinv (Φ A))) = Φ (S A) := by
    change Φ (S (Φ.symm (Φ A))) = Φ (S A)
    rw [Φ.symm_apply_apply]
  have hholo : holoEvol ((U.comp (S.comp Uinv)) (Φ A)) = Φ (holoEvol (S A)) := by
    change holoEvol (U (S (Uinv (Φ A)))) = Φ (holoEvol (S A))
    rw [hSA]
    exact (holoEvol_starAlgHom Φ.toStarAlgHom (S A)).symm
  have hleft : ∀ c : B.Alg, U.comp ((leftMulCLM c).comp Uinv) = leftMulCLM (Φ c) := fun c ↦ by
    ext x
    change Φ (c * Φ.symm x) = Φ c * x
    rw [map_mul, Φ.apply_symm_apply]
  have hright : ∀ c : B.Alg, U.comp ((rightMulCLM c).comp Uinv) = rightMulCLM (Φ c) := fun c ↦ by
    ext x
    change Φ (Φ.symm x * c) = x * Φ c
    rw [map_mul, Φ.apply_symm_apply]
  let e : (B.Alg →L[ℂ] B.Alg)ˣ := ⟨U, Uinv, hUR, hUL⟩
  have hconj_inv : ∀ X : B.Alg →L[ℂ] B.Alg,
      U.comp ((Ring.inverse X).comp Uinv) = Ring.inverse (U.comp (X.comp Uinv)) := fun X ↦ by
    ext x
    exact clm_conj_ringInverse U Uinv X hUR hUL x
  have hconj_levy : ∀ S₀ L₀ : B.Alg →L[ℂ] B.Alg,
      U.comp ((levySubordGen S₀ L₀).comp Uinv) =
        levySubordGen (U.comp (S₀.comp Uinv)) (U.comp (L₀.comp Uinv)) := fun S₀ L₀ ↦ by
    unfold levySubordGen markovResolvent
    have hsub : U.comp ((S₀ - L₀).comp Uinv) = U.comp (S₀.comp Uinv) - U.comp (L₀.comp Uinv) := by
      ext x
      change Φ (S₀ (Φ.symm x) - L₀ (Φ.symm x)) = Φ (S₀ (Φ.symm x)) - Φ (L₀ (Φ.symm x))
      rw [map_sub]
    rw [← hsub, ← hconj_inv (S₀ - L₀)]
    ext x
    change Φ (L₀ (Ring.inverse (S₀ - L₀) (S₀ (Φ.symm x)))) =
      Φ (L₀ (Φ.symm (Φ (Ring.inverse (S₀ - L₀) (Φ.symm (Φ (S₀ (Φ.symm x))))))))
    rw [Φ.symm_apply_apply, Φ.symm_apply_apply]
  have hG1 : U.comp ((levySubordGen (leftMulCLM (holoEvol (S A))) (leftMulCLM A)).comp Uinv) =
      levySubordGen (leftMulCLM (holoEvol ((U.comp (S.comp Uinv)) (Φ A)))) (leftMulCLM (Φ A)) := by
    rw [hholo, ← hleft (holoEvol (S A)), ← hleft A]
    exact hconj_levy (leftMulCLM (holoEvol (S A))) (leftMulCLM A)
  have hG2 : U.comp ((levySubordGen (rightMulCLM (star (holoEvol (S A))))
        (rightMulCLM (star A))).comp Uinv) =
      levySubordGen (rightMulCLM (star (holoEvol ((U.comp (S.comp Uinv)) (Φ A)))))
        (rightMulCLM (star (Φ A))) := by
    rw [hholo, ← map_star Φ, ← map_star Φ, ← hright (star (holoEvol (S A))), ← hright (star A)]
    exact hconj_levy (rightMulCLM (star (holoEvol (S A)))) (rightMulCLM (star A))
  have hsum : U.comp ((levySubordGen (leftMulCLM (holoEvol (S A))) (leftMulCLM A) +
        levySubordGen (rightMulCLM (star (holoEvol (S A)))) (rightMulCLM (star A))).comp Uinv) =
      levySubordGen (leftMulCLM (holoEvol ((U.comp (S.comp Uinv)) (Φ A)))) (leftMulCLM (Φ A)) +
        levySubordGen (rightMulCLM (star (holoEvol ((U.comp (S.comp Uinv)) (Φ A)))))
          (rightMulCLM (star (Φ A))) := by
    rw [← hG1, ← hG2]
    ext x
    change Φ (levySubordGen (leftMulCLM (holoEvol (S A))) (leftMulCLM A) (Φ.symm x) +
        levySubordGen (rightMulCLM (star (holoEvol (S A)))) (rightMulCLM (star A)) (Φ.symm x)) =
      Φ (levySubordGen (leftMulCLM (holoEvol (S A))) (leftMulCLM A) (Φ.symm x)) +
        Φ (levySubordGen (rightMulCLM (star (holoEvol (S A)))) (rightMulCLM (star A)) (Φ.symm x))
    rw [map_add]
  let G : B.Alg →L[ℂ] B.Alg :=
    levySubordGen (leftMulCLM (holoEvol (S A))) (leftMulCLM A) +
      levySubordGen (rightMulCLM (star (holoEvol (S A)))) (rightMulCLM (star A))
  unfold twoSidedSubordSemigroup markovSemigroup
  change U.comp ((NormedSpace.exp G).comp Uinv) = NormedSpace.exp _
  rw [← hsum]
  let _ : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom (B.Alg →L[ℂ] B.Alg) (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ ℂ (B.Alg →L[ℂ] B.Alg) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℂ (B.Alg →L[ℂ] B.Alg)
  have hconj := NormedSpace.exp_units_conj e G
  change (e : B.Alg →L[ℂ] B.Alg) * (NormedSpace.exp G * (e⁻¹ : (B.Alg →L[ℂ] B.Alg)ˣ)) =
    NormedSpace.exp ((e : B.Alg →L[ℂ] B.Alg) * (G * (e⁻¹ : (B.Alg →L[ℂ] B.Alg)ˣ)))
  simpa only [mul_assoc] using hconj.symm

/-- A continuous linear map `T : B.Alg →L[ℂ] B.Alg` is positive (`0 ≤ a → 0 ≤ T a`). -/
def IsPositiveMap (T : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, (0 : B.Alg) ≤ a → (0 : B.Alg) ≤ T a

/-- A continuous linear map `T : B.Alg →L[ℂ] B.Alg` is multiplicative (`T (a * b) = T a * T b`,
phrased in operator-composition form `T ∘ leftMulCLM a = leftMulCLM (T a) ∘ T`). -/
def IsMultiplicativeMap (T : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, T.comp (leftMulCLM a) = (leftMulCLM (T a)).comp T

/-- Internal Stinespring corner `stinespringOp K α x = star K * α x * K` on a `BoundedSystem`,
packaging complete positivity with a single observable `K : B.Alg` and a unital `*-endomorphism`
`α : B.Alg →⋆ₐ[ℂ] B.Alg`. -/
noncomputable def stinespringOp (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  (leftMulCLM (star K)).comp ((rightMulCLM K).comp (starAlgHomCLM α))

/-- Every internal Stinespring corner `stinespringOp K α` is positive (`IsPositiveMap`). -/
theorem stinespringOp_positive (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) :
    IsPositiveMap (stinespringOp K α) := fun x hx ↦ by
  change (0 : B.Alg) ≤ star K * (α x * K)
  have hαx : (0 : B.Alg) ≤ α x := by
    rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx with ⟨b, rfl⟩
    rw [map_mul, map_star]
    exact star_mul_self_nonneg (α b)
  rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hαx with ⟨c, hc⟩
  rw [hc]
  have heq : star K * (star c * c * K) = star (c * K) * (c * K) := by
    simp only [star_mul, mul_assoc]
  rw [heq]
  exact star_mul_self_nonneg (c * K)

/-- Every internal Stinespring corner `stinespringOp K α` is star-preserving
(`IsStarPreserving`). -/
theorem stinespringOp_starPreserving (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg) :
    IsStarPreserving (stinespringOp K α) := fun x ↦ by
  change star K * (α (star x) * K) = star (star K * (α x * K))
  simp only [map_star, star_mul, star_star, mul_assoc]

/-- Pre-composing `stinespringOp K α` with a unital `*-endomorphism` `β` yields
`stinespringOp K (α.comp β)`. -/
theorem stinespringOp_comp_starAlgHom (K : B.Alg) (α β : B.Alg →⋆ₐ[ℂ] B.Alg) :
    (stinespringOp K α).comp (starAlgHomCLM β) = stinespringOp K (α.comp β) := by
  ext x
  rfl

/-- Post-composing `stinespringOp K α` with a unital `*-endomorphism` `β` yields
`stinespringOp (β K) (β.comp α)`. -/
theorem starAlgHom_comp_stinespringOp (K : B.Alg) (α β : B.Alg →⋆ₐ[ℂ] B.Alg) :
    (starAlgHomCLM β).comp (stinespringOp K α) = stinespringOp (β K) (β.comp α) := by
  ext x
  change β (star K * (α x * K)) = star (β K) * (β (α x) * β K)
  simp only [map_mul, map_star]

/-- Every contractive two-sided subordinated semigroup `twoSidedSubordSemigroup S A` coincides
identically with the internal Stinespring corner
`stinespringOp (star P) (StarAlgHom.id ℂ B.Alg)`. -/
theorem twoSidedSubordSemigroup_stinespring (S : B.Alg →L[ℂ] B.Alg) {A : B.Alg}
    (hL1 : ‖(leftMulCLM (holoEvol (-S A))).comp (leftMulCLM A)‖ < 1) :
    twoSidedSubordSemigroup S A =
      stinespringOp
        (star (levySubordSemigroup (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1))
        (StarAlgHom.id ℂ B.Alg) := by
  have hcoinc := levySubordSemigroup_schrodinger_heisenberg_coincide S hL1
  rw [hcoinc]
  ext x
  change _ * (x * star _) = star (star _) * (x * star _)
  rw [star_star]

/-- For every contractive shift (`hL1`), `twoSidedSubordSemigroup S A` is positive (`IsPositiveMap`)
and star-preserving (`IsStarPreserving`). Because its single Kraus operator `P = holoEvol (-g)` is
invertible, unitality (`T 1 = 1`) already forces `P` to be unitary and hence `T` to be a
`*-automorphism` (`∃ Φ, T = starAlgHomCLM Φ.toStarAlgHom`, with `‖T‖ = 1` and
`IsMultiplicativeMap T`), so single-Kraus subordination is either non-unital or dissipation-free
unitary evolution (in particular, skew-adjoint `A` and `holoEvol (S A)` always land in this unitary
`*-automorphism`). -/
theorem levySubordSemigroup_schrodinger_heisenberg_channel (S : B.Alg →L[ℂ] B.Alg) {A : B.Alg}
    (hL1 : ‖(leftMulCLM (holoEvol (-S A))).comp (leftMulCLM A)‖ < 1) :
    IsPositiveMap (twoSidedSubordSemigroup S A) ∧
    IsStarPreserving (twoSidedSubordSemigroup S A) ∧
    (twoSidedSubordSemigroup S A 1 = 1 →
      ‖twoSidedSubordSemigroup S A‖ = 1 ∧
      IsMultiplicativeMap (twoSidedSubordSemigroup S A) ∧
      ∃ Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg,
        twoSidedSubordSemigroup S A = starAlgHomCLM Φ.toStarAlgHom) ∧
    (star A = -A → star (holoEvol (S A)) = -holoEvol (S A) →
      twoSidedSubordSemigroup S A 1 = 1 ∧
      ‖twoSidedSubordSemigroup S A‖ = 1 ∧
      IsMultiplicativeMap (twoSidedSubordSemigroup S A) ∧
      ∃ Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg,
        twoSidedSubordSemigroup S A = starAlgHomCLM Φ.toStarAlgHom) := by
  have hcoinc := levySubordSemigroup_schrodinger_heisenberg_coincide S hL1
  rcases levySubordGen_leftMulCLM_holoEvol_eq S hL1 with ⟨hrR, hrL, hG1⟩
  let T : B.Alg →L[ℂ] B.Alg := twoSidedSubordSemigroup S A
  let c : B.Alg := holoEvol (S A)
  let r : B.Alg := markovResolvent (leftMulCLM c) (leftMulCLM A) 1
  let g : B.Alg := A * r * c
  let P : B.Alg := levySubordSemigroup (leftMulCLM c) (leftMulCLM A) 1
  have hTx : ∀ y : B.Alg, T y = P * y * star P := fun y ↦ by
    have h := congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F y) hcoinc
    change T y = P * (y * star P) at h
    rwa [← mul_assoc] at h
  have hP_eq : P = holoEvol (-g) := by
    change levySubordSemigroup (leftMulCLM c) (leftMulCLM A) 1 = holoEvol (-g)
    unfold levySubordSemigroup
    rw [hG1, markovSemigroup_leftMulCLM]
    change holoEvol (-g) * 1 = holoEvol (-g)
    rw [mul_one]
  have hPinvL : holoEvol g * P = 1 := by
    rw [hP_eq]
    have h := holoEvol_add_of_commute (1 : B.Alg →L[ℂ] B.Alg) (-1) (H := g)
      ((Commute.refl g).neg_right)
    change holoEvol (g + -g) = holoEvol g * holoEvol (-g) at h
    rw [← h, add_neg_cancel, holoEvol_zero]
  have hunital_rigidity : T 1 = 1 →
      ‖T‖ = 1 ∧ IsMultiplicativeMap T ∧
      ∃ Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg, T = starAlgHomCLM Φ.toStarAlgHom := fun hunital ↦ by
    have hP1 : P * star P = 1 := by
      have h := hTx 1
      rw [hunital, mul_one] at h
      exact h.symm
    have hstarP_eq_inv : star P = holoEvol g := by
      calc star P = 1 * star P := (one_mul _).symm
        _ = (holoEvol g * P) * star P := by rw [hPinvL]
        _ = holoEvol g * (P * star P) := by rw [mul_assoc]
        _ = holoEvol g := by rw [hP1, mul_one]
    have hstarP_P : star P * P = 1 := by rw [hstarP_eq_inv, hPinvL]
    have hPnorm_sq : ‖P‖ * ‖P‖ = 1 := by
      have hcs : ‖star (star P) * star P‖ = ‖star P‖ * ‖star P‖ := CStarRing.norm_star_mul_self
      rw [star_star, hP1, norm_one, norm_star] at hcs
      exact hcs.symm
    have hle : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun y ↦ ?_
      rw [one_mul, hTx y]
      calc ‖P * y * star P‖ ≤ ‖P * y‖ * ‖star P‖ := norm_mul_le _ _
        _ ≤ (‖P‖ * ‖y‖) * ‖star P‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = (‖P‖ * ‖P‖) * ‖y‖ := by rw [norm_star]; ring
        _ = ‖y‖ := by rw [hPnorm_sq, one_mul]
    have hge : 1 ≤ ‖T‖ := by
      have h := T.le_opNorm (1 : B.Alg)
      rw [hunital, norm_one, mul_one] at h
      exact h
    have hnorm : ‖T‖ = 1 := le_antisymm hle hge
    have hmul : IsMultiplicativeMap T := fun a ↦ ContinuousLinearMap.ext fun b ↦ by
      change T (a * b) = T a * T b
      rw [hTx (a * b), hTx a, hTx b]
      calc P * (a * b) * star P = P * a * (1 * b) * star P := by rw [one_mul]; simp only [mul_assoc]
        _ = P * a * (star P * P * b) * star P := by rw [hstarP_P]
        _ = (P * a * star P) * (P * b * star P) := by simp only [mul_assoc]
    let Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg :=
      { toFun := fun y ↦ P * y * star P
        invFun := fun y ↦ star P * y * P
        left_inv := fun y ↦ by
          calc star P * (P * y * star P) * P
              = (star P * P) * y * (star P * P) := by simp only [mul_assoc]
            _ = y := by rw [hstarP_P, one_mul, mul_one]
        right_inv := fun y ↦ by
          calc P * (star P * y * P) * star P
              = (P * star P) * y * (P * star P) := by simp only [mul_assoc]
            _ = y := by rw [hP1, one_mul, mul_one]
        map_mul' := fun a b ↦ by
          calc P * (a * b) * star P
              = P * a * (1 * b) * star P := by rw [one_mul]; simp only [mul_assoc]
            _ = P * a * (star P * P * b) * star P := by rw [hstarP_P]
            _ = (P * a * star P) * (P * b * star P) := by simp only [mul_assoc]
        map_add' := fun a b ↦ by rw [mul_add, add_mul]
        map_smul' := fun z y ↦ by rw [mul_smul_comm, smul_mul_assoc]
        map_star' := fun y ↦ by
          rw [star_mul, star_mul, star_star, mul_assoc] }
    have hT_eq : T = starAlgHomCLM Φ.toStarAlgHom := by
      ext y
      exact hTx y
    exact ⟨hnorm, hmul, Φ, hT_eq⟩
  refine ⟨fun y hy ↦ ?_, fun y ↦ ?_, hunital_rigidity, fun hA hSA ↦ ?_⟩
  · change (0 : B.Alg) ≤ T y
    rw [hTx y]
    simpa only [star_star] using star_left_conjugate_nonneg hy (star P)
  · change T (star y) = star (T y)
    rw [hTx y, hTx (star y), star_mul, star_mul, star_star, mul_assoc]
  · have hr_skew : star r = -r := by
      have h1 : star (r * (c - A)) = 1 := by rw [hrL, star_one]
      rw [star_mul, star_sub, hSA, hA] at h1
      have h2 : (c - A) * (-star r) = 1 := by
        calc (c - A) * (-star r) = (-c - -A) * star r := by
              rw [mul_neg, ← neg_mul]; congr 1; abel
          _ = 1 := h1
      have h3 : r = -star r := by
        calc r = r * ((c - A) * (-star r)) := by rw [h2, mul_one]
          _ = (r * (c - A)) * (-star r) := by rw [mul_assoc]
          _ = -star r := by rw [hrL, one_mul]
      calc star r = -(-star r) := (neg_neg _).symm
        _ = -r := by rw [← h3]
    have hsym_g : c * r * A = g := by
      have hsplit : c = (c - A) + A := by abel
      calc c * r * A = ((c - A) + A) * r * A := by rw [← hsplit]
        _ = (c - A) * r * A + A * r * A := by rw [add_mul, add_mul]
        _ = A + A * r * A := by rw [hrR, one_mul]
        _ = A * (r * (c - A)) + A * r * A := by rw [hrL, mul_one]
        _ = A * r * ((c - A) + A) := by rw [← mul_assoc, ← mul_add]
        _ = g := by rw [← hsplit]
    have hg_skew : star g = -g := by
      calc star g = star c * star r * star A := by
            dsimp only [g]; rw [star_mul, star_mul, mul_assoc]
        _ = (-c) * (-r) * (-A) := by rw [hSA, hr_skew, hA]
        _ = -(c * r * A) := by simp only [neg_mul, mul_neg, neg_neg]
        _ = -g := by rw [hsym_g]
    have hstarP : star (holoEvol (-g)) = holoEvol g := by
      unfold holoEvol
      rw [neg_neg, NormedSpace.star_exp, hg_skew]
    have hT1 : T 1 = 1 := by
      rw [hTx 1, mul_one, hP_eq, hstarP]
      have h := holoEvol_add_of_commute (-1 : B.Alg →L[ℂ] B.Alg) 1 (H := g)
        ((Commute.refl g).neg_left)
      change holoEvol (-g + g) = holoEvol (-g) * holoEvol g at h
      rw [← h, neg_add_cancel, holoEvol_zero]
    exact ⟨hT1, hunital_rigidity hT1⟩

/-- Writing `P := levySubordSemigroup (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1`, the amplified
map `T_α := (leftMulCLM (α P)).comp (rightMulCLM (star (α P)))` is positive (`IsPositiveMap`),
star-preserving (`IsStarPreserving`), and intertwines `α` with `twoSidedSubordSemigroup S A`. -/
theorem twoSidedSubordSemigroup_internal_amp_positive (α : B.Alg →⋆ₐ[ℂ] B.Alg)
    (S : B.Alg →L[ℂ] B.Alg) {A : B.Alg}
    (hL1 : ‖(leftMulCLM (holoEvol (-S A))).comp (leftMulCLM A)‖ < 1) :
    IsPositiveMap ((leftMulCLM (α (levySubordSemigroup (leftMulCLM (holoEvol (S A)))
      (leftMulCLM A) 1))).comp (rightMulCLM (star (α (levySubordSemigroup
        (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1))))) ∧
    IsStarPreserving ((leftMulCLM (α (levySubordSemigroup (leftMulCLM (holoEvol (S A)))
      (leftMulCLM A) 1))).comp (rightMulCLM (star (α (levySubordSemigroup
        (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1))))) ∧
    ((leftMulCLM (α (levySubordSemigroup (leftMulCLM (holoEvol (S A)))
      (leftMulCLM A) 1))).comp (rightMulCLM (star (α (levySubordSemigroup
        (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1))))).comp (starAlgHomCLM α) =
      (starAlgHomCLM α).comp (twoSidedSubordSemigroup S A) := by
  have hcoinc := levySubordSemigroup_schrodinger_heisenberg_coincide S hL1
  let P : B.Alg := levySubordSemigroup (leftMulCLM (holoEvol (S A))) (leftMulCLM A) 1
  let Tα : B.Alg →L[ℂ] B.Alg := (leftMulCLM (α P)).comp (rightMulCLM (star (α P)))
  refine ⟨fun y hy ↦ ?_, fun y ↦ ?_, ?_⟩
  · change (0 : B.Alg) ≤ α P * (y * star (α P))
    rw [← mul_assoc]
    simpa only [star_star] using star_left_conjugate_nonneg hy (star (α P))
  · change α P * (star y * star (α P)) = star (α P * (y * star (α P)))
    rw [star_mul, star_mul, star_star, mul_assoc]
  · ext y
    have h := congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ F y) hcoinc
    change twoSidedSubordSemigroup S A y = P * (y * star P) at h
    change α P * (α y * star (α P)) = α (twoSidedSubordSemigroup S A y)
    rw [h, map_mul, map_mul, map_star]

/-- Every `BoundedSystem` has a self-adjoint observable `H` with nonzero inner derivation
`adOp H ≠ 0` (via `B.exists_not_commute` and the self-adjoint decomposition
`symGenOf`/`fluxGenOf`). -/
theorem exists_selfAdjoint_adOp_ne_zero :
    ∃ H : B.Alg, IsSelfAdjoint H ∧ adOp H ≠ 0 := by
  rcases B.exists_not_commute with ⟨x, hx⟩
  by_cases hs : adOp (symGenOf x) = 0
  · refine ⟨fluxGenOf x, isSelfAdjoint_fluxGenOf x, fun hf ↦ hx ?_⟩
    ext y
    have h1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hs
    have h2 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hf
    change (x + star x) * y - y * (x + star x) = 0 at h1
    change (Complex.I • (x - star x)) * y - y * (Complex.I • (x - star x)) = 0 at h2
    have h2' : (x - star x) * y - y * (x - star x) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub] at h2
      have hmul := congrArg ((-Complex.I) • ·) h2
      rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_zero] at hmul
    have hsum : ((2 : ℂ) • (x * y - y * x)) = 0 := by
      have hadd := congrArg₂ (· + ·) h1 h2'
      rw [add_zero] at hadd
      have hrew : ((x + star x) * y - y * (x + star x)) +
          ((x - star x) * y - y * (x - star x)) = (2 : ℂ) • (x * y - y * x) := by
        rw [add_mul, mul_add, sub_mul, mul_sub, two_smul]
        abel
      rwa [hrew] at hadd
    have hfinal := congrArg (((2 : ℂ)⁻¹) • ·) hsum
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at hfinal
    exact hfinal
  · exact ⟨symGenOf x, isSelfAdjoint_symGenOf x, hs⟩

/-- Because `B.Alg` has trivial center (`B.trivial_center`), a self-adjoint Hamiltonian `H` has
vanishing inner derivation (`adOp H = 0`) if and only if it is scalar (`H = ψ H • 1`) and generates
trivial Heisenberg evolution (`starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom = 1`). -/
theorem heisenbergEvol_eq_one_iff_adOp_eq_zero (ψ : StrongDual ℂ B.Alg) (hψ1 : ψ 1 = 1)
    {H : B.Alg} (hH : IsSelfAdjoint H) :
    adOp H = 0 ↔
      H = ψ H • (1 : B.Alg) ∧ starAlgHomCLM (heisenbergEvol H hH).toStarAlgHom = 1 := by
  constructor
  · intro had
    have hHc : H = ψ H • (1 : B.Alg) := (B.trivial_center H ψ hψ1).mp had
    refine ⟨hHc, ?_⟩
    ext y
    change unitaryEvol H * y * unitaryEvol (-H) = y
    have hcomm : unitaryEvol H * y = y * unitaryEvol H := by
      set c : ℂ := ψ H
      have hIH : Complex.I • H = algebraMap ℂ B.Alg (Complex.I * c) := by
        rw [hHc, smul_smul, Algebra.algebraMap_eq_smul_one]
      have hexp : unitaryEvol H = algebraMap ℂ B.Alg (NormedSpace.exp (Complex.I * c)) := by
        unfold unitaryEvol holoEvol
        rw [neg_neg, hIH]
        let : Module ℚ B.Alg := Module.compHom B.Alg (algebraMap ℚ ℂ)
        let : IsScalarTower ℚ ℂ B.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        let : NormedAlgebra ℚ B.Alg := NormedAlgebra.restrictScalars ℚ ℂ B.Alg
        exact (NormedSpace.map_exp (algebraMap ℂ B.Alg)
          (algebraMapCLM ℂ B.Alg).continuous (Complex.I * c)).symm
      rw [hexp, Algebra.commutes]
    rw [hcomm, mul_assoc, unitaryEvol_mul_neg, mul_one]
  · intro h
    exact (B.trivial_center H ψ hψ1).mpr h.1

/-- Every central idempotent multiplier (`E.comp (1 - E) = 0`, `E = leftMulCLM (E 1)`, and
`adOp (E 1) = 0`) is trivial (`E = 0 ∨ E = 1`, hence `E x = 0 ∨ E x = x`), ruling out nontrivial
classical superselection sector projections inside `B.Alg` (via `B.trivial_center`). -/
theorem central_idempotent_eq_zero_or_one {E : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (hleft : E = leftMulCLM (E 1)) (hcent : adOp (E 1) = 0)
    (x : B.Alg) :
    (E = 0 ∨ E = 1) ∧ (E x = 0 ∨ E x = x) := by
  obtain ⟨ψ, _, hψ_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hψ1 : ψ 1 = 1 := by simpa using hψ_one
  set c : ℂ := ψ (E 1)
  have hpc : E 1 = c • (1 : B.Alg) := (B.trivial_center (E 1) ψ hψ1).mp hcent
  have hEE1 : E (E 1) = E 1 := by
    have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (1 : B.Alg)) hE
    change E (1 - E 1) = 0 at h
    rw [map_sub] at h
    exact (sub_eq_zero.mp h).symm
  have hmul : E 1 * E 1 = E 1 := by
    have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (E 1)) hleft
    change E (E 1) = E 1 * E 1 at h
    rw [← h, hEE1]
  have hsq : c * c = c := by
    have h := congrArg ψ hmul
    conv_lhs at h => rw [hpc, smul_mul_smul_comm, mul_one, map_smul, hψ1, smul_eq_mul, mul_one]
    exact h
  have hfac : c * (c - 1) = 0 := by
    rw [mul_sub, mul_one, hsq, sub_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · have hE0 : E = 0 := by
      ext y
      have hy := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hleft
      change E y = E 1 * y at hy
      rw [hy, hpc, h0, zero_smul, zero_mul]
      rfl
    exact ⟨Or.inl hE0, Or.inl (by rw [hE0]; rfl)⟩
  · have hE1 : E = 1 := by
      ext y
      have hy := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hleft
      change E y = E 1 * y at hy
      rw [hy, hpc, sub_eq_zero.mp h1, one_smul, one_mul]
      rfl
    exact ⟨Or.inr hE1, Or.inr (by rw [hE1]; rfl)⟩

/-- Every `BoundedSystem` has a nonzero `*-preserving` derivation `D : B.Alg →L[ℂ] B.Alg`
(`IsDerivation D`, `IsStarPreserving D`, and `D x ≠ 0`). -/
theorem exists_starDerivation_nontrivial :
    ∃ (D : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      IsDerivation D ∧ IsStarPreserving D ∧ D x ≠ 0 := by
  rcases exists_selfAdjoint_adOp_ne_zero (B := B) with ⟨H, hH, had⟩
  let D : B.Alg →L[ℂ] B.Alg := Complex.I • adOp H
  have hD_ne : D ≠ 0 := fun h0 ↦ had (by
    have h := congrArg ((-Complex.I) • ·) h0
    simpa [D, smul_smul] using h)
  have hnotall : ¬ ∀ y : B.Alg, D y = 0 := fun hall ↦ hD_ne (ContinuousLinearMap.ext hall)
  push Not at hnotall
  rcases hnotall with ⟨x, hx⟩
  refine ⟨D, x, fun a ↦ ?_, fun a ↦ ?_, hx⟩
  · apply ContinuousLinearMap.ext; intro y
    change Complex.I • (H * (a * y) - (a * y) * H) =
      (Complex.I • (H * a - a * H)) * y + a * (Complex.I • (H * y - y * H))
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
    congr 1
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  · change Complex.I • (H * star a - star a * H) = star (Complex.I • (H * a - a * H))
    rw [star_smul, star_sub, star_mul, star_mul, hH.star_eq, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]

end ThermalUnitaryBridge
