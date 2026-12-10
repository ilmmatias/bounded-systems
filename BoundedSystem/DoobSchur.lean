module

public import BoundedSystem.Fractional
public import BoundedSystem.Dynamics

/-!
This module develops the noncommutative Doob `h`-transform and Schur-complement reduction for any
`BoundedSystem`:

- Left multiplication `leftMulCLM`, similarity Doob `h`-transform `doobSim L h`, normalized Doob
  transform `doobNormSim L h`, and conservative Doob operator `doobGen L h`.
- Schur complement `schurProj E L Dinv` and harmonic extension `schurHarmonicExt E L Dinv` on linear
  maps, proving conservation under Kron reduction (`schurProj_conservative`) and commutation of
  Schur decimation with `doobSim` (`schurProj_doobSim_comm`, `schurProj_comp_doobSim_comm`).
- Quadratic carré du champ `genCarreDuChamp L x`, with Kadison-Schwarz positivity, derivation
  invariance, the second-variation curvature identity for harmonic scores, harmonic whitening, and
  the martingale quadratic-variation identity.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable {B : BoundedSystem.{u}}

section DoobTransform

/-- Similarity Doob `h`-transform `x ↦ h⁻¹ * L (h * x)` on linear operators. -/
noncomputable def doobSim (L : B.Alg →L[ℂ] B.Alg) (h : B.Alg) : B.Alg →L[ℂ] B.Alg :=
  (leftMulCLM (Ring.inverse h)).comp (L.comp (leftMulCLM h))

/-- Normalized Doob `h`-transform `x ↦ (L h)⁻¹ * L (h * x)` on linear operators. -/
noncomputable def doobNormSim (L : B.Alg →L[ℂ] B.Alg) (h : B.Alg) : B.Alg →L[ℂ] B.Alg :=
  (leftMulCLM (Ring.inverse (L h))).comp (L.comp (leftMulCLM h))

/-- Conservative Doob `h`-transform `x ↦ h⁻¹ * L (h * x) - (h⁻¹ * L h) * x` of a linear operator
`L`. -/
noncomputable def doobGen (L : B.Alg →L[ℂ] B.Alg) (h : B.Alg) : B.Alg →L[ℂ] B.Alg :=
  doobSim L h - leftMulCLM (Ring.inverse h * L h)

/-- A continuous linear operator `E` is a conditional expectation if `E 1 = 1`, `E` is
`*-preserving`, and `E` satisfies the left and right bimodule properties. -/
def IsCondExp (E : B.Alg →L[ℂ] B.Alg) : Prop :=
  E 1 = 1 ∧ IsStarPreserving E ∧
    ∀ a : B.Alg,
      E.comp (leftMulCLM (E a)) = (leftMulCLM (E a)).comp E ∧
      E.comp (rightMulCLM (E a)) = (rightMulCLM (E a)).comp E

/-- A continuous linear operator `Φ` satisfies the Kadison-Schwarz inequality. -/
def IsKadisonSchwarz (Φ : B.Alg →L[ℂ] B.Alg) : Prop :=
  ∀ a : B.Alg, Φ (star a) * Φ a ≤ Φ (star a * a)

private theorem holoEvol_mul_neg (V : B.Alg) : holoEvol V * holoEvol (-V) = 1 := by
  have h := holoEvol_add_of_commute (1 : B.Alg →L[ℂ] B.Alg) (-1 : B.Alg →L[ℂ] B.Alg)
    ((Commute.refl V).neg_right)
  change holoEvol (V + -V) = holoEvol V * holoEvol (-V) at h
  rw [add_neg_cancel, holoEvol_zero] at h
  exact h.symm

private theorem holoEvol_neg_mul (V : B.Alg) : holoEvol (-V) * holoEvol V = 1 := by
  simpa [neg_neg] using holoEvol_mul_neg (-V)

private theorem ringInverse_holoEvol (V : B.Alg) :
    Ring.inverse (holoEvol V) = holoEvol (-V) :=
  Ring.inverse_unit ⟨holoEvol V, holoEvol (-V), holoEvol_mul_neg V, holoEvol_neg_mul V⟩

private theorem isCondExp_holoEvol {E : B.Alg →L[ℂ] B.Alg} (hE : IsCondExp E) (V : B.Alg) :
    E (holoEvol (E V)) = holoEvol (E V) := by
  have hpow : ∀ n : ℕ, E ((-E V) ^ n) = (-E V) ^ n := by
    intro n
    induction n with
    | zero => simpa using hE.1
    | succ n ih =>
      rw [pow_succ']
      have hneg : -E V = E (-V) := (map_neg E V).symm
      have hm : E (E (-V) * (E (-V)) ^ n) = E (-V) * E ((E (-V)) ^ n) :=
        congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T ((E (-V)) ^ n)) (hE.2.2 (-V)).1
      rw [hneg, hm, ← hneg, ih]
  unfold holoEvol
  rw [NormedSpace.exp_eq_tsum ℂ]
  have hsum : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (-E V) ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℂ) (-E V))
  rw [E.map_tsum hsum]
  congr 1
  ext n
  rw [map_smul, hpow n]

private theorem isCondExp_comm_leftMul_holoEvol {E : B.Alg →L[ℂ] B.Alg} (hE : IsCondExp E)
    (V : B.Alg) :
    E.comp (leftMulCLM (holoEvol (E V))) = (leftMulCLM (holoEvol (E V))).comp E := by
  rw [← isCondExp_holoEvol hE V]
  exact (hE.2.2 (holoEvol (E V))).1

theorem doobNormSim_of_harmonic {L E : B.Alg →L[ℂ] B.Alg} (hLE : L.comp E = E) (h : B.Alg) :
    doobNormSim L (E h) = doobSim L (E h) := by
  have hharm : L (E h) = E h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T h) hLE
  ext x
  change Ring.inverse (L (E h)) * L (E h * x) = Ring.inverse (E h) * L (E h * x)
  rw [hharm]

theorem doobNormSim_one {L E : B.Alg →L[ℂ] B.Alg} (hE : IsCondExp E) (hLE : L.comp E = E)
    (V : B.Alg) :
    doobNormSim L (holoEvol (E V)) 1 = 1 := by
  have hharm : L (holoEvol (E V)) = holoEvol (E V) := by
    rw [← isCondExp_holoEvol hE V]
    exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (holoEvol (E V))) hLE
  change Ring.inverse (L (holoEvol (E V))) * L (holoEvol (E V) * 1) = 1
  rw [mul_one, hharm, ringInverse_holoEvol, holoEvol_neg_mul]

theorem doobSim_one {L E : B.Alg →L[ℂ] B.Alg} (hE : IsCondExp E) (hLE : L.comp E = E)
    (V : B.Alg) :
    doobSim L (holoEvol (E V)) 1 = 1 := by
  have hharm : L (holoEvol (E V)) = holoEvol (E V) := by
    rw [← isCondExp_holoEvol hE V]
    exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (holoEvol (E V))) hLE
  change Ring.inverse (holoEvol (E V)) * L (holoEvol (E V) * 1) = 1
  rw [mul_one, hharm, ringInverse_holoEvol, holoEvol_neg_mul]

theorem doobGen_one (L : B.Alg →L[ℂ] B.Alg) (h : B.Alg) :
    doobGen L h 1 = 0 := by
  change Ring.inverse h * L (h * 1) - (Ring.inverse h * L h) * 1 = 0
  rw [mul_one, mul_one, sub_self]

theorem doobGen_of_harmonic {L E : B.Alg →L[ℂ] B.Alg} (hLE : L.comp E = 0) (h : B.Alg) :
    doobGen L (E h) = doobSim L (E h) := by
  have hharm : L (E h) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T h) hLE
  ext x
  change Ring.inverse (E h) * L (E h * x) - (Ring.inverse (E h) * L (E h)) * x =
    Ring.inverse (E h) * L (E h * x)
  rw [hharm, mul_zero, zero_mul, sub_zero]

/-- For a `P`-harmonic exponential gauge `holoEvol (E V)`, `doobNormSim P _ - 1` equals
`doobGen (P - 1) _`. -/
theorem doobNormSim_sub_one_eq_doobGen {P E : B.Alg →L[ℂ] B.Alg} (hE : IsCondExp E)
    (hPE : P.comp E = E) (V : B.Alg) :
    doobNormSim P (holoEvol (E V)) - 1 = doobGen (P - 1) (holoEvol (E V)) := by
  set h : B.Alg := holoEvol (E V)
  have hharm : P h = h := by
    rw [show h = E h from (isCondExp_holoEvol hE V).symm]
    exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T h) hPE
  have hgL : Ring.inverse h * h = 1 := by
    dsimp only [h]; rw [ringInverse_holoEvol, holoEvol_neg_mul]
  ext x
  change Ring.inverse (P h) * P (h * x) - x =
    Ring.inverse h * (P (h * x) - h * x) - (Ring.inverse h * (P h - h)) * x
  rw [hharm, sub_self, mul_zero, zero_mul, sub_zero, mul_sub, ← mul_assoc, hgL, one_mul]

end DoobTransform

section SchurComplement

/-- Schur complement of `L` onto the kept subspace of a linear projection `E`, given a
complement-block inverse `Dinv` of `(1 - E) ∘ L ∘ (1 - E)`. -/
noncomputable def schurProj (E L Dinv : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  E.comp (L.comp E) -
    E.comp (L.comp ((1 - E).comp (Dinv.comp ((1 - E).comp (L.comp E)))))

/-- Schur harmonic extension `E - (1 - E) ∘ Dinv ∘ (1 - E) ∘ L ∘ E` to the eliminated block. -/
noncomputable def schurHarmonicExt (E L Dinv : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  E - (1 - E).comp (Dinv.comp ((1 - E).comp (L.comp E)))

/-- The Schur harmonic extension agrees with `E` on the kept block. -/
theorem schurHarmonicExt_kept {E : B.Alg →L[ℂ] B.Alg} (hE : E.comp (1 - E) = 0)
    (L Dinv : B.Alg →L[ℂ] B.Alg) :
    E.comp (schurHarmonicExt E L Dinv) = E := by
  have hE' : ∀ y : B.Alg, E (E y) = E y := fun y ↦ by
    have h0 : E (y - E y) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  ext x
  change E (E x - (1 - E) (Dinv ((1 - E) (L (E x))))) = E x
  rw [map_sub, hE']
  have h0 : E ((1 - E) (Dinv ((1 - E) (L (E x))))) = 0 := by
    simp only [sub_apply, one_apply_eq_self, map_sub, hE', sub_self]
  rw [h0, sub_zero]

/-- The Schur harmonic extension is harmonic on the eliminated `(1 - E)` block. -/
theorem schurHarmonicExt_harmonic (E : B.Alg →L[ℂ] B.Alg) {L Dinv : B.Alg →L[ℂ] B.Alg}
    (hLDinv : (1 - E).comp (L.comp ((1 - E).comp (Dinv.comp (1 - E)))) = 1 - E) :
    (1 - E).comp (L.comp (schurHarmonicExt E L Dinv)) = 0 := by
  have hLDinv' : ∀ y : B.Alg, (1 - E) (L ((1 - E) (Dinv ((1 - E) y)))) = (1 - E) y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hLDinv
  ext x
  change (1 - E) (L (E x - (1 - E) (Dinv ((1 - E) (L (E x)))))) = 0
  rw [map_sub, map_sub, hLDinv', sub_self]

/-- Applying `E ∘ L` to the harmonic extension yields `schurProj E L Dinv`. -/
theorem schurHarmonicExt_reduced (E L Dinv : B.Alg →L[ℂ] B.Alg) :
    E.comp (L.comp (schurHarmonicExt E L Dinv)) = schurProj E L Dinv := by
  ext x
  change E (L (E x - (1 - E) (Dinv ((1 - E) (L (E x)))))) =
    E (L (E x)) - E (L ((1 - E) (Dinv ((1 - E) (L (E x))))))
  rw [map_sub, map_sub]

/-- Kron reduction of a conservative operator (`L 1 = 0`) is conservative on the kept block. -/
theorem schurProj_conservative {E : B.Alg →L[ℂ] B.Alg} (hE : E.comp (1 - E) = 0)
    {L Dinv : B.Alg →L[ℂ] B.Alg} (hcons : L 1 = 0)
    (hDinvL : Dinv.comp ((1 - E).comp (L.comp (1 - E))) = 1 - E) :
    schurProj E L Dinv (E 1) = 0 := by
  have hE' : ∀ y : B.Alg, E (E y) = E y := fun y ↦ by
    have h0 : E (y - E y) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  have hDinvL' : ∀ y : B.Alg, Dinv ((1 - E) (L ((1 - E) y))) = (1 - E) y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hDinvL
  have hQ_idem : ∀ y : B.Alg, (1 - E) ((1 - E) y) = (1 - E) y := fun y ↦ by
    simp only [sub_apply, one_apply_eq_self, map_sub, hE']
    abel
  have hPQ : E 1 + (1 - E) 1 = 1 := by
    simp only [sub_apply, one_apply_eq_self]
    abel
  have hLP : L (E 1) = -L ((1 - E) 1) := by
    have hadd : L (E 1) + L ((1 - E) 1) = 0 := by rw [← map_add, hPQ, hcons]
    exact eq_neg_of_add_eq_zero_left hadd
  have hDinv_LP : Dinv ((1 - E) (L (E 1))) = -(1 - E) 1 := by
    rw [hLP, map_neg, map_neg, hDinvL' 1]
  change E (L (E (E 1))) - E (L ((1 - E) (Dinv ((1 - E) (L (E (E 1))))))) = 0
  rw [hE', hDinv_LP, map_neg, hQ_idem, map_neg, map_neg, sub_neg_eq_add,
    ← map_add, ← map_add, hPQ, hcons, map_zero]

private theorem doobSim_block_inv_aux {E L Dinv : B.Alg →L[ℂ] B.Alg} (V : B.Alg)
    (hcomm : E.comp (leftMulCLM (holoEvol V)) = (leftMulCLM (holoEvol V)).comp E)
    (hDinvL : Dinv.comp ((1 - E).comp (L.comp (1 - E))) = 1 - E) :
    (doobSim Dinv (holoEvol V)).comp
        ((1 - E).comp ((doobSim L (holoEvol V)).comp (1 - E))) = 1 - E := by
  set h : B.Alg := holoEvol V
  have hL : Ring.inverse h * h = 1 := by
    change Ring.inverse (holoEvol V) * holoEvol V = 1
    rw [ringInverse_holoEvol, holoEvol_neg_mul]
  have hR : h * Ring.inverse h = 1 := by
    change holoEvol V * Ring.inverse (holoEvol V) = 1
    rw [ringInverse_holoEvol, holoEvol_mul_neg]
  have hcomm' : ∀ y : B.Alg, E (h * y) = h * E y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hcomm
  have hDinvL' : ∀ y : B.Alg, Dinv ((1 - E) (L ((1 - E) y))) = (1 - E) y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hDinvL
  have hcomm_Q : ∀ y : B.Alg, (1 - E) (h * y) = h * (1 - E) y := fun y ↦ by
    simp only [sub_apply, one_apply_eq_self, hcomm', mul_sub]
  have hcomm_g : ∀ y : B.Alg, E (Ring.inverse h * y) = Ring.inverse h * E y := fun y ↦ by
    calc E (Ring.inverse h * y)
        = Ring.inverse h * (h * E (Ring.inverse h * y)) := by rw [← mul_assoc, hL, one_mul]
      _ = Ring.inverse h * E (h * (Ring.inverse h * y)) := by rw [hcomm']
      _ = Ring.inverse h * E y := by rw [← mul_assoc, hR, one_mul]
  have hcomm_gQ : ∀ y : B.Alg, (1 - E) (Ring.inverse h * y) = Ring.inverse h * (1 - E) y :=
    fun y ↦ by
      simp only [sub_apply, one_apply_eq_self, hcomm_g, mul_sub]
  ext x
  change Ring.inverse h * Dinv (h * (1 - E) (Ring.inverse h * L (h * (1 - E) x))) = (1 - E) x
  rw [hcomm_gQ, ← mul_assoc, hR, one_mul, ← hcomm_Q, hDinvL' (h * x), hcomm_Q, ← mul_assoc,
    hL, one_mul]

/-- The similarity Doob gauge transform preserves the `(1 - E)`-block inverse property for any
conditional expectation `E` and exponential gauge `holoEvol (E V)`. -/
theorem doobSim_block_inv {E L Dinv : B.Alg →L[ℂ] B.Alg} (hE : IsCondExp E)
    (hDinvL : Dinv.comp ((1 - E).comp (L.comp (1 - E))) = 1 - E) (V : B.Alg) :
    (doobSim Dinv (holoEvol (E V))).comp
        ((1 - E).comp ((doobSim L (holoEvol (E V))).comp (1 - E))) = 1 - E :=
  doobSim_block_inv_aux (E V) (isCondExp_comm_leftMul_holoEvol hE V) hDinvL

private theorem schurProj_doobSim_comm_aux {E L Dinv : B.Alg →L[ℂ] B.Alg} (V : B.Alg)
    (hcomm : E.comp (leftMulCLM (holoEvol V)) = (leftMulCLM (holoEvol V)).comp E) :
    schurProj E (doobSim L (holoEvol V)) (doobSim Dinv (holoEvol V)) =
      doobSim (schurProj E L Dinv) (holoEvol V) := by
  set h : B.Alg := holoEvol V
  have hL : Ring.inverse h * h = 1 := by
    change Ring.inverse (holoEvol V) * holoEvol V = 1
    rw [ringInverse_holoEvol, holoEvol_neg_mul]
  have hR : h * Ring.inverse h = 1 := by
    change holoEvol V * Ring.inverse (holoEvol V) = 1
    rw [ringInverse_holoEvol, holoEvol_mul_neg]
  have hcomm' : ∀ y : B.Alg, E (h * y) = h * E y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hcomm
  have hcomm_g : ∀ y : B.Alg, E (Ring.inverse h * y) = Ring.inverse h * E y := fun y ↦ by
    calc E (Ring.inverse h * y)
        = Ring.inverse h * (h * E (Ring.inverse h * y)) := by rw [← mul_assoc, hL, one_mul]
      _ = Ring.inverse h * E (h * (Ring.inverse h * y)) := by rw [hcomm']
      _ = Ring.inverse h * E y := by rw [← mul_assoc, hR, one_mul]
  have hcomm_gQ : ∀ y : B.Alg, (1 - E) (Ring.inverse h * y) = Ring.inverse h * (1 - E) y :=
    fun y ↦ by
      simp only [sub_apply, one_apply_eq_self, hcomm_g, mul_sub]
  have hQ_cancel : ∀ y : B.Alg, h * (1 - E) (Ring.inverse h * y) = (1 - E) y := fun y ↦ by
    rw [hcomm_gQ, ← mul_assoc, hR, one_mul]
  ext x
  change E (Ring.inverse h * L (h * E x)) -
      E (Ring.inverse h * L (h * (1 - E)
        (Ring.inverse h * Dinv (h * (1 - E) (Ring.inverse h * L (h * E x)))))) =
    Ring.inverse h * (E (L (E (h * x))) -
      E (L ((1 - E) (Dinv ((1 - E) (L (E (h * x))))))))
  simp only [hcomm', hcomm_g, hQ_cancel, mul_sub]

/-- Schur-complement decimation onto a conditional expectation `E` commutes with the similarity Doob
transform `doobSim _ (holoEvol (E V))`. -/
theorem schurProj_doobSim_comm {E L Dinv : B.Alg →L[ℂ] B.Alg} (hE : IsCondExp E) (V : B.Alg) :
    schurProj E (doobSim L (holoEvol (E V))) (doobSim Dinv (holoEvol (E V))) =
      doobSim (schurProj E L Dinv) (holoEvol (E V)) :=
  schurProj_doobSim_comm_aux (E V) (isCondExp_comm_leftMul_holoEvol hE V)

/-- Composed Schur-complement decimation onto nested conditional expectations `E, F` (`E ∘ F = F`)
commutes with `doobSim _ (holoEvol (F V))`. -/
theorem schurProj_comp_doobSim_comm {E F L Dinv Finv : B.Alg →L[ℂ] B.Alg}
    (hE : IsCondExp E) (hF : IsCondExp F) (hEF : E.comp F = F) (V : B.Alg) :
    schurProj F (schurProj E (doobSim L (holoEvol (F V))) (doobSim Dinv (holoEvol (F V))))
        (doobSim Finv (holoEvol (F V))) =
      doobSim (schurProj F (schurProj E L Dinv) Finv) (holoEvol (F V)) := by
  have hEFh : E (holoEvol (F V)) = holoEvol (F V) := by
    rw [← isCondExp_holoEvol hF V]
    exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (holoEvol (F V))) hEF
  have hcommE : E.comp (leftMulCLM (holoEvol (F V))) = (leftMulCLM (holoEvol (F V))).comp E := by
    rw [← hEFh]
    exact (hE.2.2 (holoEvol (F V))).1
  rw [schurProj_doobSim_comm_aux (F V) hcommE,
    schurProj_doobSim_comm_aux (F V) (isCondExp_comm_leftMul_holoEvol hF V)]

end SchurComplement

section CarreDuChampMetric

/-- Quadratic carré du champ `L (x* x) - x* L x - L (x*) x` of a linear operator `L`. -/
def genCarreDuChamp (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  L (star x * x) - star x * L x - L (star x) * x

theorem genCarreDuChamp_one {L : B.Alg →L[ℂ] B.Alg} (hcons : L 1 = 0) :
    genCarreDuChamp L 1 = 0 := by
  unfold genCarreDuChamp
  rw [star_one, one_mul, one_mul, hcons, zero_mul, sub_self, sub_zero]

theorem genCarreDuChamp_isSelfAdjoint {L : B.Alg →L[ℂ] B.Alg} (hLstar : IsStarPreserving L)
    (x : B.Alg) :
    IsSelfAdjoint (genCarreDuChamp L x) := by
  change star (L (star x * x) - star x * L x - L (star x) * x) =
    L (star x * x) - star x * L x - L (star x) * x
  have h1 : star (L (star x * x)) = L (star x * x) := by
    rw [← hLstar (star x * x), star_mul, star_star]
  have h2 : star (star x * L x) = L (star x) * x := by
    rw [star_mul, star_star, hLstar x]
  have h3 : star (L (star x) * x) = star x * L x := by
    rw [star_mul, hLstar x, star_star]
  rw [star_sub, star_sub, h1, h2, h3]
  abel

theorem genCarreDuChamp_add_op (M N L : B.Alg →L[ℂ] B.Alg)
    (hL : L = M + N) (x : B.Alg) :
    genCarreDuChamp L x = genCarreDuChamp M x + genCarreDuChamp N x := by
  subst hL
  unfold genCarreDuChamp
  simp only [add_apply, mul_add, add_mul]
  abel

/-- Adding any derivation `D` leaves `genCarreDuChamp` invariant. -/
theorem genCarreDuChamp_add_derivation (L D L' : B.Alg →L[ℂ] B.Alg)
    (hL' : L' = L + D) (hD : IsDerivation D) (x : B.Alg) :
    genCarreDuChamp L' x = genCarreDuChamp L x := by
  rw [genCarreDuChamp_add_op L D L' hL' x]
  unfold genCarreDuChamp
  have hDx : D (star x * x) = D (star x) * x + star x * D x :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) (hD (star x))
  rw [hDx]
  have h0 : D (star x) * x + star x * D x - star x * D x - D (star x) * x = 0 := by abel
  rw [h0, add_zero]

/-- Kadison-Schwarz splitting of `genCarreDuChamp (Φ - 1) x` for a `*-preserving` linear operator
`Φ`. -/
theorem genCarreDuChamp_sub_one_eq_kadison_schwarz {Φ : B.Alg →L[ℂ] B.Alg}
    (hΦstar : IsStarPreserving Φ) (x : B.Alg) :
    genCarreDuChamp (Φ - 1) x =
      (Φ (star x * x) - Φ (star x) * Φ x) + star (Φ x - x) * (Φ x - x) := by
  unfold genCarreDuChamp
  simp only [sub_apply, one_apply_eq_self]
  rw [star_sub, ← hΦstar x]
  noncomm_ring

/-- Positivity `0 ≤ genCarreDuChamp (Φ - 1) x` for any `*-preserving` Kadison-Schwarz operator
`Φ`. -/
theorem genCarreDuChamp_nonneg_of_kadison_schwarz {Φ : B.Alg →L[ℂ] B.Alg}
    (hΦstar : IsStarPreserving Φ) (hKS : IsKadisonSchwarz Φ) (x : B.Alg) :
    (0 : B.Alg) ≤ genCarreDuChamp (Φ - 1) x := by
  rw [genCarreDuChamp_sub_one_eq_kadison_schwarz hΦstar x]
  exact add_nonneg (sub_nonneg.mpr (hKS x)) (star_mul_self_nonneg (Φ x - x))

/-- On the range of a `*-preserving` harmonic projection `E` (`L ∘ E = 0`), the carré du champ
reduces to `L (star (E x) * E x)`. -/
theorem genCarreDuChamp_of_harmonic {L E : B.Alg →L[ℂ] B.Alg}
    (hLE : L.comp E = 0) (hEstar : IsStarPreserving E) (x : B.Alg) :
    genCarreDuChamp L (E x) = L (star (E x) * E x) := by
  have hx : L (E x) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hLE
  have hsx : L (star (E x)) = 0 := by
    rw [← hEstar x]
    exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (star x)) hLE
  unfold genCarreDuChamp
  rw [hx, hsx, mul_zero, zero_mul, sub_zero, sub_zero]

/-- Second-variation curvature equation `-L (-(star (E x) * E x)) = genCarreDuChamp L (E x)` on the
range of any `*-preserving` harmonic projection `E` (`L ∘ E = 0`). -/
theorem curvature_eq_genCarreDuChamp_of_harmonic {L E : B.Alg →L[ℂ] B.Alg}
    (hLE : L.comp E = 0) (hEstar : IsStarPreserving E) (x : B.Alg) :
    -L (-(star (E x) * E x)) = genCarreDuChamp L (E x) := by
  rw [map_neg, neg_neg, genCarreDuChamp_of_harmonic hLE hEstar x]

/-- For a conditional expectation `E` and `E`-harmonic step operator `Φ` (`E ∘ Φ ∘ E = E`), the step
increment `Φ (E x) - E x` is annihilated by `E` against `star (E x)`. -/
theorem harmonic_whitening_op {E Φ : B.Alg →L[ℂ] B.Alg}
    (hE : IsCondExp E) (hEΦ : E.comp (Φ.comp E) = E) (x : B.Alg) :
    E (star (E x) * (Φ (E x) - E x)) = 0 := by
  have hharm : E (Φ (E x)) = E x := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hEΦ
  have hEx : E (E x) = E x := by
    have h : E (E x * 1) = E x * E 1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) (hE.2.2 x).1
    rwa [mul_one, hE.1, mul_one] at h
  have hm : E (E (star x) * (Φ (E x) - E x)) = E (star x) * E (Φ (E x) - E x) :=
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (Φ (E x) - E x)) (hE.2.2 (star x)).1
  rw [← hE.2.1 x, hm, map_sub, hharm, hEx, sub_self, mul_zero]

/-- For a `*-endomorphism` step `α` and conditional expectation `E` with `E ∘ α ∘ E = E`, the
conditional squared increment of `E x` equals `genCarreDuChamp (E ∘ α - 1) (E x)`. -/
theorem martingale_increment_eq_genCarreDuChamp {E : B.Alg →L[ℂ] B.Alg}
    (α : B.Alg →⋆ₐ[ℂ] B.Alg) (hE : IsCondExp E)
    (hEα : E.comp ((starAlgHomCLM α).comp E) = E) (x : B.Alg) :
    E (star (α (E x) - E x) * (α (E x) - E x)) =
      genCarreDuChamp (E.comp (starAlgHomCLM α) - 1) (E x) := by
  have hharm : E (α (E x)) = E x := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hEα
  have hEx : E (E x) = E x := by
    have h : E (E x * 1) = E x * E 1 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) (hE.2.2 x).1
    rwa [mul_one, hE.1, mul_one] at h
  have hharmS : E (α (star (E x))) = star (E x) := by
    rw [← hE.2.1 x]
    exact congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (star x)) hEα
  have hEsx : E (star (E x)) = star (E x) := by
    rw [← hE.2.1 x]
    have h : E (E (star x) * 1) = E (star x) * E 1 :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) (hE.2.2 (star x)).1
    rwa [mul_one, hE.1, mul_one] at h
  have hL0 : E (star (E x) * (α (E x) - E x)) = 0 := by
    have hm : E (E (star x) * (α (E x) - E x)) = E (star x) * E (α (E x) - E x) :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (α (E x) - E x)) (hE.2.2 (star x)).1
    rw [← hE.2.1 x, hm, map_sub, hharm, hEx, sub_self, mul_zero]
  have hR0 : E ((α (star (E x)) - star (E x)) * E x) = 0 := by
    have hm : E ((α (star (E x)) - star (E x)) * E x) =
        E (α (star (E x)) - star (E x)) * E x :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (α (star (E x)) - star (E x))) (hE.2.2 x).2
    rw [hm, map_sub, hharmS, hEsx, sub_self, zero_mul]
  have hExx : E (star (E x) * E x) = star (E x) * E x := by
    have hm : E (E (star x) * E x) = E (star x) * E (E x) :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (E x)) (hE.2.2 (star x)).1
    rw [← hE.2.1 x, hm, hEx]
  have hid : star (α (E x) - E x) * (α (E x) - E x) =
      (α (star (E x) * E x) - star (E x) * E x) -
        (α (star (E x)) - star (E x)) * E x - star (E x) * (α (E x) - E x) := by
    rw [star_sub, map_mul, map_star]
    noncomm_ring
  have hLE : (E.comp (starAlgHomCLM α) - 1).comp E = 0 := by
    ext y
    have hy : E (α (E y)) = E y := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hEα
    change E (α (E y)) - E y = 0
    rw [hy, sub_self]
  rw [hid, map_sub, map_sub, hL0, hR0, sub_zero, sub_zero, map_sub, hExx,
    genCarreDuChamp_of_harmonic hLE hE.2.1 x]
  rfl

/-- Covariance of `schurProj` under any unital `*-endomorphism` `Φ` intertwining `(E, E')`,
`(L, L')`, and `(Dinv, Dinv')`. -/
theorem schurProj_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {E E' L L' Dinv Dinv' : B.Alg →L[ℂ] B.Alg}
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E)
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L)
    (hD : Dinv'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp Dinv) (x : B.Alg) :
    schurProj E' L' Dinv' (Φ x) = Φ (schurProj E L Dinv x) := by
  have hE' : ∀ y : B.Alg, E' (Φ y) = Φ (E y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
  have hL' : ∀ y : B.Alg, L' (Φ y) = Φ (L y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hL
  have hD' : ∀ y : B.Alg, Dinv' (Φ y) = Φ (Dinv y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hD
  have h1E' : ∀ y : B.Alg, ((1 : B.Alg →L[ℂ] B.Alg) - E') (Φ y) =
      Φ (((1 : B.Alg →L[ℂ] B.Alg) - E) y) := fun y ↦ by
    change Φ y - E' (Φ y) = Φ (y - E y)
    rw [hE', map_sub]
  change E' (L' (E' (Φ x))) - E' (L' (((1 : B.Alg →L[ℂ] B.Alg) - E')
      (Dinv' (((1 : B.Alg →L[ℂ] B.Alg) - E') (L' (E' (Φ x))))))) =
    Φ (E (L (E x)) - E (L (((1 : B.Alg →L[ℂ] B.Alg) - E)
      (Dinv (((1 : B.Alg →L[ℂ] B.Alg) - E) (L (E x)))))))
  rw [hE', hL', h1E', hD', h1E', hL', hE', hE', map_sub]

/-- Covariance of `schurHarmonicExt` under any unital `*-endomorphism` `Φ` intertwining `(E, E')`,
`(L, L')`, and `(Dinv, Dinv')`. -/
theorem schurHarmonicExt_starAlgHom {Φ : B.Alg →⋆ₐ[ℂ] B.Alg}
    {E E' L L' Dinv Dinv' : B.Alg →L[ℂ] B.Alg}
    (hE : E'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp E)
    (hL : L'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp L)
    (hD : Dinv'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp Dinv) (x : B.Alg) :
    schurHarmonicExt E' L' Dinv' (Φ x) = Φ (schurHarmonicExt E L Dinv x) := by
  have hE' : ∀ y : B.Alg, E' (Φ y) = Φ (E y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
  have hL' : ∀ y : B.Alg, L' (Φ y) = Φ (L y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hL
  have hD' : ∀ y : B.Alg, Dinv' (Φ y) = Φ (Dinv y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hD
  have h1E' : ∀ y : B.Alg, ((1 : B.Alg →L[ℂ] B.Alg) - E') (Φ y) =
      Φ (((1 : B.Alg →L[ℂ] B.Alg) - E) y) := fun y ↦ by
    change Φ y - E' (Φ y) = Φ (y - E y)
    rw [hE', map_sub]
  change E' (Φ x) - ((1 : B.Alg →L[ℂ] B.Alg) - E')
      (Dinv' (((1 : B.Alg →L[ℂ] B.Alg) - E') (L' (E' (Φ x))))) =
    Φ (E x - ((1 : B.Alg →L[ℂ] B.Alg) - E)
      (Dinv (((1 : B.Alg →L[ℂ] B.Alg) - E) (L (E x)))))
  rw [hE', hL', h1E', hD', h1E', map_sub]

/-- Every `BoundedSystem` has a nontrivial conditional expectation `E` (`IsCondExp E`,
`IsKadisonSchwarz E`, `E ≠ 1`, `E ≠ 0`) together with a nontrivial involutive `*-automorphism` `Φ`
(`Φ.symm = Φ`, `Φ x ≠ x`) satisfying `E ∘ Φ ∘ E = E`. -/
theorem exists_condExp_compatAut :
    ∃ (E : B.Alg →L[ℂ] B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg) (x : B.Alg),
      IsCondExp E ∧ IsKadisonSchwarz E ∧ E ≠ 1 ∧ E ≠ 0 ∧
        Φ.symm = Φ ∧ Φ x ≠ x ∧
        E.comp ((starAlgHomCLM Φ.toStarAlgHom).comp E) = E := by
  rcases B.exists_involutive_starAlgEquiv_ne_refl with ⟨Φ, x, hΦinv, hΦx⟩
  have hΦ2 : ∀ y : B.Alg, Φ (Φ y) = y := fun y ↦ by simpa [hΦinv] using Φ.apply_symm_apply y
  let E : B.Alg →L[ℂ] B.Alg := ((1 / 2 : ℝ) : ℂ) • (1 + starAlgHomCLM Φ.toStarAlgHom)
  have hE_apply : ∀ y : B.Alg, E y = ((1 / 2 : ℝ) : ℂ) • (y + Φ y) := fun _ ↦ rfl
  have hE1 : E 1 = 1 := by
    rw [hE_apply, map_one, ← two_smul ℂ (1 : B.Alg), smul_smul]
    norm_num
  have hEstar : IsStarPreserving E := fun y ↦ by
    rw [hE_apply, hE_apply, map_star, star_smul, star_add, Complex.star_def, Complex.conj_ofReal]
  have hΦE : ∀ y : B.Alg, Φ (E y) = E y := fun y ↦ by
    rw [hE_apply, map_smul, map_add, hΦ2, add_comm]
  have hEbim : ∀ a : B.Alg,
      E.comp (leftMulCLM (E a)) = (leftMulCLM (E a)).comp E ∧
      E.comp (rightMulCLM (E a)) = (rightMulCLM (E a)).comp E := fun a ↦ by
    constructor
    · apply ContinuousLinearMap.ext; intro y
      change E (E a * y) = E a * E y
      rw [hE_apply (E a * y), hE_apply y, map_mul, hΦE, ← mul_add, mul_smul_comm]
    · apply ContinuousLinearMap.ext; intro y
      change E (y * E a) = E y * E a
      rw [hE_apply (y * E a), hE_apply y, map_mul, hΦE, ← add_mul, smul_mul_assoc]
  have hE_ks : IsKadisonSchwarz E := fun y ↦ by
    have hdiff : E (star y * y) - E (star y) * E y =
        ((1 / 4 : ℝ) : ℂ) • (star (y - Φ y) * (y - Φ y)) := by
      rw [hE_apply, hE_apply, hE_apply, map_mul, map_star, smul_mul_smul_comm,
        star_sub, add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
      have hhalf : ((1 / 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) := by norm_num
      have hquarter : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [hquarter, smul_add, hhalf, add_smul, add_smul]
      simp only [smul_add, smul_sub]
      abel
    have hnonneg : (0 : B.Alg) ≤ ((1 / 4 : ℝ) : ℂ) • (star (y - Φ y) * (y - Φ y)) := by
      have h4 : (0 : ℝ) ≤ (1 / 4 : ℝ) := by norm_num
      have hsmul : ((1 / 4 : ℝ) : ℂ) • (star (y - Φ y) * (y - Φ y)) =
          (1 / 4 : ℝ) • (star (y - Φ y) * (y - Φ y)) := by
        exact (Complex.coe_smul (1 / 4 : ℝ) (star (y - Φ y) * (y - Φ y))).symm
      rw [hsmul]
      exact smul_nonneg h4 (star_mul_self_nonneg (y - Φ y))
    exact sub_nonneg.mp (hdiff ▸ hnonneg)
  have hE_ne1 : E ≠ 1 := by
    intro h1
    have hx := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) h1
    rw [hE_apply] at hx
    change ((1 / 2 : ℝ) : ℂ) • (x + Φ x) = x at hx
    have h2x := congrArg ((2 : ℂ) • ·) hx
    rw [smul_smul, show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_smul, two_smul] at h2x
    exact hΦx (add_left_cancel h2x)
  have hE_ne0 : E ≠ 0 := by
    intro h0
    have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) h0
    rw [hE1] at h
    exact one_ne_zero h
  have hEΦE : E.comp ((starAlgHomCLM Φ.toStarAlgHom).comp E) = E := by
    apply ContinuousLinearMap.ext; intro y
    change E (Φ (E y)) = E y
    rw [hΦE]
    have h := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) (hEbim y).1
    change E (E y * 1) = E y * E 1 at h
    rwa [mul_one, hE1, mul_one] at h
  exact ⟨E, Φ, x, ⟨hE1, hEstar, hEbim⟩, hE_ks, hE_ne1, hE_ne0, hΦinv, hΦx, hEΦE⟩

/-- Every `BoundedSystem` has a nontrivial conditional expectation `E` (`IsCondExp E`,
`IsKadisonSchwarz E`, `E x ≠ x`, `E ≠ 0`). -/
theorem exists_condExp_nontrivial :
    ∃ (E : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      IsCondExp E ∧ IsKadisonSchwarz E ∧ E x ≠ x ∧ E ≠ 0 := by
  rcases B.exists_condExp_compatAut with ⟨E, _, _, hE, hKS, hne1, hne0, _, _, _⟩
  have hnotall : ¬ ∀ y : B.Alg, E y = y := fun hall ↦
    hne1 (ContinuousLinearMap.ext hall)
  push Not at hnotall
  rcases hnotall with ⟨x, hx⟩
  exact ⟨E, x, hE, hKS, hx, hne0⟩

end CarreDuChampMetric

end BoundedSystem
