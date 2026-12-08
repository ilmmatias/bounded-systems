module

public import BoundedSystem.Fractional

/-!
This module develops the noncommutative Doob `h`-transform and Schur-complement (Kron) reduction on
`B.Alg` for any `BoundedSystem`:

- Left multiplication `leftMulCLM`, similarity Doob `h`-transform `doobSim L h`, normalized Doob
  transform `doobNormSim L h`, and conservative Doob operator `doobGen L h`.
- Schur complement `schurProj E L Dinv` and harmonic extension `schurHarmonicExt E L Dinv` on
  linear maps, proving conservation under Kron reduction (`schurProj_conservative`) and
  commutation of Schur decimation with `doobSim` (`schurProj_doobSim_comm`,
  `schurProj_comp_doobSim_comm`).
- Quadratic carré du champ `genCarreDuChamp L x`, with Kadison-Schwarz positivity, derivation
  invariance, the second-variation curvature identity for harmonic scores, harmonic whitening, the
  martingale quadratic-variation identity, and the witnesses `exists_nondiag_doobNormSim` and
  `exists_doob_carreDuChamp_witness`.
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

theorem doobNormSim_of_harmonic {L : B.Alg →L[ℂ] B.Alg} {h : B.Alg} (hharm : L h = h) :
    doobNormSim L h = doobSim L h := by
  ext x
  change Ring.inverse (L h) * L (h * x) = Ring.inverse h * L (h * x)
  rw [hharm]

private theorem ringInverse_eq_of_invOp {a : B.Alg} {Hinv : B.Alg →L[ℂ] B.Alg}
    (hL : Hinv.comp (leftMulCLM a) = 1) (hR : (leftMulCLM a).comp Hinv = 1) :
    Ring.inverse a = Hinv 1 ∧ Hinv 1 * a = 1 ∧ a * Hinv 1 = 1 := by
  have hL' : ∀ y : B.Alg, Hinv (a * y) = y := fun y ↦ congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hL
  have hR' : ∀ y : B.Alg, a * Hinv y = y := fun y ↦ congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hR
  have hgR : a * Hinv 1 = 1 := hR' 1
  have hgL : Hinv 1 * a = 1 := by
    have h1 : a * (Hinv 1 * a) = a * 1 := by rw [← mul_assoc, hgR, one_mul, mul_one]
    have h2 := congrArg Hinv h1
    rwa [hL' (Hinv 1 * a), hL' 1] at h2
  exact ⟨Ring.inverse_unit ⟨a, Hinv 1, hgR, hgL⟩, hgL, hgR⟩

theorem doobNormSim_one {L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL : Hinv.comp (leftMulCLM (L h)) = 1) (hR : (leftMulCLM (L h)).comp Hinv = 1) :
    doobNormSim L h 1 = 1 := by
  rcases ringInverse_eq_of_invOp hL hR with ⟨hinv, hgL, _⟩
  change Ring.inverse (L h) * L (h * 1) = 1
  rw [mul_one, hinv, hgL]

theorem doobSim_one {L Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hharm : L h = h) (hL : Hinv.comp (leftMulCLM h) = 1) (hR : (leftMulCLM h).comp Hinv = 1) :
    doobSim L h 1 = 1 := by
  rcases ringInverse_eq_of_invOp hL hR with ⟨hinv, hgL, _⟩
  change Ring.inverse h * L (h * 1) = 1
  rw [mul_one, hharm, hinv, hgL]

theorem doobGen_one (L : B.Alg →L[ℂ] B.Alg) (h : B.Alg) :
    doobGen L h 1 = 0 := by
  change Ring.inverse h * L (h * 1) - (Ring.inverse h * L h) * 1 = 0
  rw [mul_one, mul_one, sub_self]

theorem doobGen_of_harmonic {L : B.Alg →L[ℂ] B.Alg} {h : B.Alg} (hharm : L h = 0) :
    doobGen L h = doobSim L h := by
  ext x
  change Ring.inverse h * L (h * x) - (Ring.inverse h * L h) * x = Ring.inverse h * L (h * x)
  rw [hharm, mul_zero, zero_mul, sub_zero]

/-- For a `P`-harmonic invertible gauge (`P h = h`), `doobNormSim P h - 1` equals
`doobGen (P - 1) h`. -/
theorem doobNormSim_sub_one_eq_doobGen {P Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hharm : P h = h) (hL : Hinv.comp (leftMulCLM h) = 1) (hR : (leftMulCLM h).comp Hinv = 1) :
    doobNormSim P h - 1 = doobGen (P - 1) h := by
  rcases ringInverse_eq_of_invOp hL hR with ⟨hinv, hgL, _⟩
  ext x
  change Ring.inverse (P h) * P (h * x) - x =
    Ring.inverse h * (P (h * x) - h * x) - (Ring.inverse h * (P h - h)) * x
  rw [hharm, hinv, sub_self, mul_zero, zero_mul, sub_zero, mul_sub, ← mul_assoc, hgL, one_mul]

end DoobTransform

section SchurComplement

/-- Schur complement (Kron reduction) of `L` onto the kept subspace of a linear projection `E`,
given a complement-block inverse `Dinv` of `(1 - E) ∘ L ∘ (1 - E)`. -/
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

/-- The similarity Doob gauge transform preserves the `(1 - E)`-block inverse property whenever `E`
commutes with left multiplication by `h`. -/
theorem doobSim_block_inv {E L Dinv Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL' : Hinv.comp (leftMulCLM h) = 1) (hR' : (leftMulCLM h).comp Hinv = 1)
    (hcomm : E.comp (leftMulCLM h) = (leftMulCLM h).comp E)
    (hDinvL : Dinv.comp ((1 - E).comp (L.comp (1 - E))) = 1 - E) :
    (doobSim Dinv h).comp ((1 - E).comp ((doobSim L h).comp (1 - E))) = 1 - E := by
  rcases ringInverse_eq_of_invOp hL' hR' with ⟨hinv, hgL, hgR⟩
  have hcomm' : ∀ y : B.Alg, E (h * y) = h * E y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hcomm
  have hDinvL' : ∀ y : B.Alg, Dinv ((1 - E) (L ((1 - E) y))) = (1 - E) y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hDinvL
  have hL : Ring.inverse h * h = 1 := by rw [hinv]; exact hgL
  have hR : h * Ring.inverse h = 1 := by rw [hinv]; exact hgR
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

/-- Schur-complement decimation onto `E` commutes with the similarity Doob `h`-transform whenever
`E` commutes with left multiplication by `h`. -/
theorem schurProj_doobSim_comm {E L Dinv Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL' : Hinv.comp (leftMulCLM h) = 1) (hR' : (leftMulCLM h).comp Hinv = 1)
    (hcomm : E.comp (leftMulCLM h) = (leftMulCLM h).comp E) :
    schurProj E (doobSim L h) (doobSim Dinv h) = doobSim (schurProj E L Dinv) h := by
  rcases ringInverse_eq_of_invOp hL' hR' with ⟨hinv, hgL, hgR⟩
  have hcomm' : ∀ y : B.Alg, E (h * y) = h * E y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hcomm
  have hL : Ring.inverse h * h = 1 := by rw [hinv]; exact hgL
  have hR : h * Ring.inverse h = 1 := by rw [hinv]; exact hgR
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

/-- Composed Schur-complement decimation commutes with `doobSim` whenever both kept projections `E`
and `F` commute with left multiplication by `h`. -/
theorem schurProj_comp_doobSim_comm {E F L Dinv Finv Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hL : Hinv.comp (leftMulCLM h) = 1) (hR : (leftMulCLM h).comp Hinv = 1)
    (hcommE : E.comp (leftMulCLM h) = (leftMulCLM h).comp E)
    (hcommF : F.comp (leftMulCLM h) = (leftMulCLM h).comp F) :
    schurProj F (schurProj E (doobSim L h) (doobSim Dinv h)) (doobSim Finv h) =
      doobSim (schurProj F (schurProj E L Dinv) Finv) h := by
  rw [schurProj_doobSim_comm hL hR hcommE, schurProj_doobSim_comm hL hR hcommF]

end SchurComplement

section CarreDuChampMetric

/-- Quadratic carré du champ `L (x* x) - x* L x - L (x*) x` of a linear operator `L`. -/
def genCarreDuChamp (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  L (star x * x) - star x * L x - L (star x) * x

theorem genCarreDuChamp_one {L : B.Alg →L[ℂ] B.Alg} (hcons : L 1 = 0) :
    genCarreDuChamp L 1 = 0 := by
  unfold genCarreDuChamp
  rw [star_one, one_mul, one_mul, hcons, zero_mul, sub_self, sub_zero]

theorem genCarreDuChamp_isSelfAdjoint {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hLstar_x : L (star x) = star (L x))
    (hLstar_xx : star (L (star x * x)) = L (star x * x)) :
    IsSelfAdjoint (genCarreDuChamp L x) := by
  change star (L (star x * x) - star x * L x - L (star x) * x) =
    L (star x * x) - star x * L x - L (star x) * x
  have h2 : star (star x * L x) = L (star x) * x := by
    rw [star_mul, star_star, hLstar_x]
  have h3 : star (L (star x) * x) = star x * L x := by
    rw [star_mul, hLstar_x, star_star]
  rw [star_sub, star_sub, hLstar_xx, h2, h3]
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
    (hL' : L' = L + D) {x : B.Alg}
    (hD : D (star x * x) = D (star x) * x + star x * D x) :
    genCarreDuChamp L' x = genCarreDuChamp L x := by
  rw [genCarreDuChamp_add_op L D L' hL' x]
  unfold genCarreDuChamp
  rw [hD]
  have h0 : D (star x) * x + star x * D x - star x * D x - D (star x) * x = 0 := by abel
  rw [h0, add_zero]

/-- Kadison-Schwarz splitting of `genCarreDuChamp (Φ - 1) x` for a `*-preserving` linear operator
`Φ`. -/
theorem genCarreDuChamp_sub_one_eq_kadison_schwarz {Φ : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hΦstar : Φ (star x) = star (Φ x)) :
    genCarreDuChamp (Φ - 1) x =
      (Φ (star x * x) - Φ (star x) * Φ x) + star (Φ x - x) * (Φ x - x) := by
  unfold genCarreDuChamp
  simp only [sub_apply, one_apply_eq_self]
  rw [star_sub, ← hΦstar]
  noncomm_ring

/-- Positivity `0 ≤ genCarreDuChamp (Φ - 1) x` for any `*-preserving` Kadison-Schwarz operator `Φ`.
-/
theorem genCarreDuChamp_nonneg_of_kadison_schwarz {Φ : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hΦstar : Φ (star x) = star (Φ x))
    (hKS : Φ (star x) * Φ x ≤ Φ (star x * x)) :
    (0 : B.Alg) ≤ genCarreDuChamp (Φ - 1) x := by
  rw [genCarreDuChamp_sub_one_eq_kadison_schwarz hΦstar]
  exact add_nonneg (sub_nonneg.mpr hKS) (star_mul_self_nonneg (Φ x - x))

/-- For a harmonic element (`L x = 0`, `L (star x) = 0`), the carré du champ reduces to
`L (star x * x)`. -/
theorem genCarreDuChamp_of_harmonic {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hx : L x = 0) (hsx : L (star x) = 0) :
    genCarreDuChamp L x = L (star x * x) := by
  unfold genCarreDuChamp
  rw [hx, hsx, mul_zero, zero_mul, sub_zero, sub_zero]

/-- Second-variation curvature equation `-L (-(star x * x)) = genCarreDuChamp L x` for any harmonic
element (`L x = 0`, `L (star x) = 0`). -/
theorem curvature_eq_genCarreDuChamp_of_harmonic {L : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hx : L x = 0) (hsx : L (star x) = 0) :
    -L (-(star x * x)) = genCarreDuChamp L x := by
  rw [map_neg, neg_neg, genCarreDuChamp_of_harmonic hx hsx]

/-- For a conditional expectation `E` and step operator `Φ`, the step increment `Φ x - x` of any
adapted `E`-harmonic element (`E x = x`, `E (Φ x) = x`) is annihilated by `E` against `star x`. -/
theorem harmonic_whitening_op {E Φ : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hmod : E (star x * (Φ x - x)) = star x * E (Φ x - x))
    (hharm : E (Φ x) = x) (hEx : E x = x) :
    E (star x * (Φ x - x)) = 0 := by
  rw [hmod, map_sub, hharm, hEx, sub_self, mul_zero]

/-- For a `*-endomorphism` step `α` and conditional expectation `E`, the conditional squared
increment `E (star (α x - x) * (α x - x))` of an adapted `E`-martingale element equals the carré du
champ `genCarreDuChamp (E ∘ α - 1) x`. -/
theorem martingale_increment_eq_genCarreDuChamp {E : B.Alg →L[ℂ] B.Alg}
    (α : B.Alg →⋆ₐ[ℂ] B.Alg) {x : B.Alg}
    (hmodL : E (star x * (α x - x)) = star x * E (α x - x))
    (hmodR : E ((α (star x) - star x) * x) = E (α (star x) - star x) * x)
    (hharm : E (α x) = x) (hEx : E x = x)
    (hharmS : E (α (star x)) = star x) (hEsx : E (star x) = star x)
    (hExx : E (star x * x) = star x * x) :
    E (star (α x - x) * (α x - x)) =
      genCarreDuChamp (E.comp (starAlgHomCLM α) - 1) x := by
  have hL0 : E (star x * (α x - x)) = 0 := by
    rw [hmodL, map_sub, hharm, hEx, sub_self, mul_zero]
  have hR0 : E ((α (star x) - star x) * x) = 0 := by
    rw [hmodR, map_sub, hharmS, hEsx, sub_self, zero_mul]
  have hid : star (α x - x) * (α x - x) =
      (α (star x * x) - star x * x) - (α (star x) - star x) * x - star x * (α x - x) := by
    rw [star_sub, map_mul, map_star]
    noncomm_ring
  have hLx : (E.comp (starAlgHomCLM α) - 1) x = 0 := by
    change E (α x) - x = 0
    rw [hharm, sub_self]
  have hLsx : (E.comp (starAlgHomCLM α) - 1) (star x) = 0 := by
    change E (α (star x)) - star x = 0
    rw [hharmS, sub_self]
  rw [hid, map_sub, map_sub, hL0, hR0, sub_zero, sub_zero, map_sub, hExx,
    genCarreDuChamp_of_harmonic hLx hLsx]
  rfl

end CarreDuChampMetric

section NonDiagonalAndMetricWitnesses

/-- On every `BoundedSystem`, there exists a transfer operator `T`, a nonzero off-diagonal
transition `e` annihilated by `T`, and a non-diagonal invertible Doob gauge `h` failing to commute
with `e * star e` whose unital Doob transform `doobNormSim T h` maps `e` to a nonzero element. -/
theorem exists_nondiag_doobNormSim :
    ∃ (T : B.Alg →L[ℂ] B.Alg) (e : B.Alg),
      e * star e + star e * e = 1 ∧ e ≠ 0 ∧
      T e = 0 ∧
      Ring.inverse (1 + star e) * (1 + star e) = 1 ∧
      (1 + star e) * Ring.inverse (1 + star e) = 1 ∧
      Ring.inverse (T (1 + star e)) * T (1 + star e) = 1 ∧
      T (1 + star e) * Ring.inverse (T (1 + star e)) = 1 ∧
      ¬ Commute (1 + star e) (e * star e) ∧
      doobNormSim T (1 + star e) 1 = 1 ∧
      doobNormSim T (1 + star e) e ≠ 0 := by
  rcases B.exists_square_zero_step with ⟨e, he_ne, hinv, hmul, hsum⟩
  have hee : e * e = 0 := by
    rw [hinv, sub_mul, one_mul, mul_add, mul_one] at hmul
    have h1 : (1 : B.Alg) - e * e = 1 := by
      have h2 : (1 : B.Alg) + e - (e + e * e) = 1 - e * e := by abel
      rwa [h2] at hmul
    exact sub_eq_self.mp h1
  have hse_sq : star e * star e = 0 := by
    have h := congrArg star hee
    simpa only [star_mul, star_zero] using h
  let P : B.Alg := e * star e
  let Q : B.Alg := star e * e
  have hPsa : star P = P := by dsimp only [P]; rw [star_mul, star_star]
  have hQeq : Q = 1 - P := eq_sub_of_add_eq' hsum
  have heP : e * P = 0 := by
    dsimp only [P]; rw [← mul_assoc, hee, zero_mul]
  have hQe : Q * e = 0 := by
    dsimp only [Q]; rw [mul_assoc, hee, mul_zero]
  have hPe : P * e = e := by
    have h1 := congrArg (· * e) hsum
    rw [add_mul, one_mul] at h1
    change P * e + Q * e = e at h1
    rw [hQe, add_zero] at h1
    exact h1
  have hPP : P * P = P := by
    dsimp only [P]; rw [← mul_assoc, hPe]
  have hQQ : Q * Q = Q := by
    rw [hQeq, sub_mul, one_mul, mul_sub, mul_one, hPP]; abel
  have hPse : P * star e = 0 := by
    have h := congrArg star heP
    rwa [star_mul, hPsa, star_zero] at h
  have hseP : star e * P = star e := by
    have h := congrArg star hPe
    rwa [star_mul, hPsa] at h
  have hseQ : star e * Q = 0 := by
    rw [hQeq, mul_sub, mul_one, hseP, sub_self]
  have hPQ0 : P * Q = 0 := by
    rw [hQeq, mul_sub, mul_one, hPP, sub_self]
  let T : B.Alg →L[ℂ] B.Alg :=
    (leftMulCLM P).comp (rightMulCLM P) + (leftMulCLM Q).comp (rightMulCLM Q)
  have hT1 : T 1 = 1 := by
    change P * (1 * P) + Q * (1 * Q) = 1
    rw [one_mul, one_mul, hPP, hQQ]; exact hsum
  have hTe : T e = 0 := by
    change P * (e * P) + Q * (e * Q) = 0
    rw [heP, mul_zero, ← mul_assoc, hQe, zero_mul, add_zero]
  have hTse : T (star e) = 0 := by
    change P * (star e * P) + Q * (star e * Q) = 0
    rw [hseP, hPse, hseQ, mul_zero, add_zero]
  have hTQ : T Q = Q := by
    change P * (Q * P) + Q * (Q * Q) = Q
    rw [← mul_assoc, hPQ0, zero_mul, zero_add, hQQ, hQQ]
  let h : B.Alg := 1 + star e
  let g : B.Alg := 1 - star e
  have hgL : g * h = 1 := by
    dsimp only [g, h]; rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hse_sq]; abel
  have hgR : h * g = 1 := by
    dsimp only [g, h]; rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hse_sq]; abel
  have hinv_h : Ring.inverse h = g := Ring.inverse_unit ⟨h, g, hgR, hgL⟩
  have hTh : T h = 1 := by
    dsimp only [h]; rw [map_add, hT1, hTse, add_zero]
  have hinv_Th : Ring.inverse (T h) = 1 := by rw [hTh, Ring.inverse_one]
  have hnot_comm : ¬ Commute h P := by
    intro hc
    have heq := hc.eq
    dsimp only [h] at heq
    rw [add_mul, mul_add, one_mul, mul_one, hseP, hPse, add_zero] at heq
    have hse0 : star e = 0 := by
      have h1' := congrArg (· - P) heq
      simpa only [add_sub_cancel_left, sub_self] using h1'
    exact he_ne (by simpa only [star_star, star_zero] using congrArg star hse0)
  have hhe : h * e = e + Q := by
    dsimp only [h]; rw [add_mul, one_mul]
  have hdn_e : doobNormSim T h e = Q := by
    change Ring.inverse (T h) * T (h * e) = Q
    rw [hinv_Th, one_mul, hhe, map_add, hTe, zero_add, hTQ]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ he_ne (star_mul_self_eq_zero.mp h0)
  refine ⟨T, e, hsum, he_ne, hTe,
    by rw [hinv_h]; exact hgL, by rw [hinv_h]; exact hgR,
    by rw [hinv_Th, hTh, one_mul], by rw [hinv_Th, hTh, one_mul],
    hnot_comm, (by change Ring.inverse (T h) * T (h * 1) = 1; rw [mul_one, hinv_Th, hTh, one_mul]),
    by rw [hdn_e]; exact hQ_ne⟩

/-- Every `BoundedSystem` admits a unital transfer operator `P` with conservative operator
`L = P - 1`, an invertible Doob gauge `h = 1 + star x`, and a nonzero element `x` whose carré du
champ `genCarreDuChamp L x` is nonzero and nonnegative, with nontrivial Doob deformation. -/
theorem exists_doob_carreDuChamp_witness :
    ∃ (P L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      Ring.inverse (1 + star x) * (1 + star x) = 1 ∧
      (1 + star x) * Ring.inverse (1 + star x) = 1 ∧
      P 1 = 1 ∧ L = P - 1 ∧
      L 1 = 0 ∧
      doobGen L (1 + star x) 1 = 0 ∧
      (doobNormSim P (1 + star x) - 1) 1 = 0 ∧
      (0 : B.Alg) ≤ genCarreDuChamp L x ∧
      genCarreDuChamp L x ≠ 0 ∧
      doobGen L (1 + star x) ≠ L ∧
      doobNormSim P (1 + star x) - 1 ≠ L := by
  rcases B.exists_square_zero_step with ⟨x, hx_ne, hinv, hmul, hsum⟩
  have hxx : x * x = 0 := by
    rw [hinv, sub_mul, one_mul, mul_add, mul_one] at hmul
    have h1 : (1 : B.Alg) - x * x = 1 := by
      have h2 : (1 : B.Alg) + x - (x + x * x) = 1 - x * x := by abel
      rwa [h2] at hmul
    exact sub_eq_self.mp h1
  have hse_sq : star x * star x = 0 := by
    have h := congrArg star hxx
    simpa only [star_mul, star_zero] using h
  let P0 : B.Alg := x * star x
  let Q0 : B.Alg := star x * x
  have hP0sa : star P0 = P0 := by dsimp only [P0]; rw [star_mul, star_star]
  have hQ0eq : Q0 = 1 - P0 := eq_sub_of_add_eq' hsum
  have hxP0 : x * P0 = 0 := by
    dsimp only [P0]; rw [← mul_assoc, hxx, zero_mul]
  have hQ0x : Q0 * x = 0 := by
    dsimp only [Q0]; rw [mul_assoc, hxx, mul_zero]
  have hP0x : P0 * x = x := by
    have h1 := congrArg (· * x) hsum
    rw [add_mul, one_mul, hQ0x, add_zero] at h1
    exact h1
  have hP0P0 : P0 * P0 = P0 := by
    dsimp only [P0]; rw [← mul_assoc, hP0x]
  have hQ0Q0 : Q0 * Q0 = Q0 := by
    rw [hQ0eq, sub_mul, one_mul, mul_sub, mul_one, hP0P0]; abel
  have hP0sx : P0 * star x = 0 := by
    have h := congrArg star hxP0
    rwa [star_mul, hP0sa, star_zero] at h
  have hsxP0 : star x * P0 = star x := by
    have h := congrArg star hP0x
    rwa [star_mul, hP0sa] at h
  have hsxQ0 : star x * Q0 = 0 := by
    rw [hQ0eq, mul_sub, mul_one, hsxP0, sub_self]
  have hP0Q0 : P0 * Q0 = 0 := by
    rw [hQ0eq, mul_sub, mul_one, hP0P0, sub_self]
  let h : B.Alg := 1 + star x
  let g : B.Alg := 1 - star x
  have hgL : g * h = 1 := by
    dsimp only [g, h]; rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hse_sq]; abel
  have hgR : h * g = 1 := by
    dsimp only [g, h]; rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hse_sq]; abel
  have hinv_h : Ring.inverse h = g := Ring.inverse_unit ⟨h, g, hgR, hgL⟩
  let P : B.Alg →L[ℂ] B.Alg :=
    (leftMulCLM P0).comp (rightMulCLM P0) + (leftMulCLM Q0).comp (rightMulCLM Q0)
  let L : B.Alg →L[ℂ] B.Alg := P - 1
  have hP1 : P 1 = 1 := by
    change P0 * (1 * P0) + Q0 * (1 * Q0) = 1
    rw [one_mul, one_mul, hP0P0, hQ0Q0]; exact hsum
  have hL1 : L 1 = 0 := by change P 1 - 1 = 0; rw [hP1, sub_self]
  have hPx : P x = 0 := by
    change P0 * (x * P0) + Q0 * (x * Q0) = 0
    rw [hxP0, mul_zero, ← mul_assoc, hQ0x, zero_mul, add_zero]
  have hPsx : P (star x) = 0 := by
    change P0 * (star x * P0) + Q0 * (star x * Q0) = 0
    rw [hsxP0, hP0sx, hsxQ0, mul_zero, add_zero]
  have hPQ0 : P Q0 = Q0 := by
    change P0 * (Q0 * P0) + Q0 * (Q0 * Q0) = Q0
    rw [← mul_assoc, hP0Q0, zero_mul, zero_add, hQ0Q0, hQ0Q0]
  have hPh : P h = 1 := by dsimp only [h]; rw [map_add, hP1, hPsx, add_zero]
  have hLx : L x = -x := by change P x - x = -x; rw [hPx, zero_sub]
  have hLsx : L (star x) = -star x := by change P (star x) - star x = -star x; rw [hPsx, zero_sub]
  have hLQ0 : L Q0 = 0 := by change P Q0 - Q0 = 0; rw [hPQ0, sub_self]
  have hLh : L h = -star x := by change P h - h = -star x; rw [hPh]; dsimp only [h]; abel
  have hcdc : genCarreDuChamp L x = Q0 + Q0 := by
    unfold genCarreDuChamp
    change L Q0 - star x * L x - L (star x) * x = Q0 + Q0
    rw [hLQ0, hLx, hLsx, mul_neg, neg_mul, zero_sub, neg_neg, sub_neg_eq_add]
  have hcdc_nn : (0 : B.Alg) ≤ genCarreDuChamp L x := by
    rw [hcdc]
    exact add_nonneg (star_mul_self_nonneg x) (star_mul_self_nonneg x)
  have hQ0_ne : Q0 ≠ 0 := fun h0 ↦ hx_ne (star_mul_self_eq_zero.mp h0)
  have h2Q0_ne : Q0 + Q0 ≠ 0 := by
    intro h0
    have h2 : (2 : ℂ) • Q0 = 0 := by rwa [two_smul]
    have h1 := congrArg (((2 : ℂ)⁻¹) • ·) h2
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at h1
    exact hQ0_ne h1
  have hcdc_ne : genCarreDuChamp L x ≠ 0 := by rw [hcdc]; exact h2Q0_ne
  have hhx : h * x = x + Q0 := by dsimp only [h]; rw [add_mul, one_mul]
  have hdoobGen_x : doobGen L h x = -x + (Q0 + Q0) := by
    change Ring.inverse h * L (h * x) - (Ring.inverse h * L h) * x = _
    rw [hinv_h, hhx, map_add, hLx, hLQ0, add_zero, hLh]
    dsimp only [g]
    rw [sub_mul, one_mul, mul_neg, mul_neg, sub_mul, one_mul, neg_mul, hse_sq, sub_zero]
    change -x - -Q0 - -Q0 = -x + (Q0 + Q0)
    abel
  refine ⟨P, L, x, ?_, ?_, hP1, rfl, hL1, doobGen_one L h, ?_, hcdc_nn, hcdc_ne, ?_, ?_⟩
  · rw [hinv_h]; exact hgL
  · rw [hinv_h]; exact hgR
  · change Ring.inverse (P h) * P (h * 1) - 1 = 0
    rw [mul_one, hPh, Ring.inverse_one, mul_one, sub_self]
  · intro heq
    have hx := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) heq
    change doobGen L h x = L x at hx
    rw [hdoobGen_x, hLx] at hx
    have h0 : Q0 + Q0 = 0 := by
      have h1 := congrArg (fun u : B.Alg ↦ x + u) hx
      simpa only [add_neg_cancel_left, add_neg_cancel] using h1
    exact h2Q0_ne h0
  · intro heq
    have hx := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) heq
    change doobNormSim P h x - x = L x at hx
    have hdn_x : doobNormSim P h x = Q0 := by
      change Ring.inverse (P h) * P (h * x) = Q0
      rw [hPh, Ring.inverse_one, one_mul, hhx, map_add, hPx, zero_add, hPQ0]
    rw [hdn_x, hLx] at hx
    have h0 : Q0 = 0 := by
      have h1 := congrArg (fun u : B.Alg ↦ u + x) hx
      simpa only [sub_add_cancel, neg_add_cancel] using h1
    exact hQ0_ne h0

end NonDiagonalAndMetricWitnesses

end BoundedSystem
