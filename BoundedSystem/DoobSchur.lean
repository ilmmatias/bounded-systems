module

public import BoundedSystem.Fractional

/-!
This module develops the noncommutative Doob `h`-transform and Schur-complement (Kron) reduction
on `B.Alg` for any `BoundedSystem`:

- Left multiplication `leftMulCLM`, similarity Doob `h`-transform `doobSim L h`, normalized Doob
  transform `doobNormSim L h`, conservative Doob generator `doobGen L h`, and Doob expectation
  functional `doobExpect ω h`.
- Projection-operator Schur complement `schurProj E L Dinv` and harmonic extension
  `schurHarmonicExt E L Dinv` on bounded linear maps, proving conservation under Kron reduction
  (`schurProj_conservative`) and commutation of Schur decimation with `doobSim`
  (`schurProj_doobSim_comm`, `schurProj_comp_doobSim_comm`).
- Branch conductance `effConductance`, resistance scaling `resScaleFactor`, Kigami resistance
  dimension `kigamiResDim`, and walk-dimension ratio `kigamiWalkRatio`.
- Quadratic carré du champ `genCarreDuChamp L x` and diffusion metric `diffMetric ω L x`, with
  Kadison-Schwarz positivity, derivation invariance, the second-variation curvature identity for
  harmonic scores, harmonic whitening, the martingale quadratic-variation isometry, and the
  witnesses `exists_nondiag_doobNormSim` and `exists_doob_diffMetric_witness`.
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable {B : BoundedSystem.{u}}

section DoobTransform

/-- Similarity Doob `h`-transform `x ↦ h⁻¹ * L (h * x)` on bounded linear operators. -/
noncomputable def doobSim (L : B.Alg →L[ℂ] B.Alg) (h : B.Alg) : B.Alg →L[ℂ] B.Alg :=
  (leftMulCLM (Ring.inverse h)).comp (L.comp (leftMulCLM h))

/-- Normalized Doob `h`-transform `x ↦ (L h)⁻¹ * L (h * x)` on bounded linear operators. -/
noncomputable def doobNormSim (L : B.Alg →L[ℂ] B.Alg) (h : B.Alg) : B.Alg →L[ℂ] B.Alg :=
  (leftMulCLM (Ring.inverse (L h))).comp (L.comp (leftMulCLM h))

/-- Conservative Doob `h`-transform `x ↦ h⁻¹ * L (h * x) - (h⁻¹ * L h) * x` of a generator `L`. -/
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

/-- For a `P`-harmonic invertible gauge (`P h = h`), the generator `doobNormSim P h - 1` of the
normalized Doob transition operator equals `doobGen (P - 1) h`. -/
theorem doobNormSim_sub_one_eq_doobGen {P Hinv : B.Alg →L[ℂ] B.Alg} {h : B.Alg}
    (hharm : P h = h) (hL : Hinv.comp (leftMulCLM h) = 1) (hR : (leftMulCLM h).comp Hinv = 1) :
    doobNormSim P h - 1 = doobGen (P - 1) h := by
  rcases ringInverse_eq_of_invOp hL hR with ⟨hinv, hgL, _⟩
  ext x
  change Ring.inverse (P h) * P (h * x) - x =
    Ring.inverse h * (P (h * x) - h * x) - (Ring.inverse h * (P h - h)) * x
  rw [hharm, hinv, sub_self, mul_zero, zero_mul, sub_zero, mul_sub, ← mul_assoc, hgL, one_mul]

/-- Doob expectation functional `a ↦ (ω h)⁻¹ * ω (h * a)`. -/
noncomputable def doobExpect (ω : B.Alg →ₚ[ℂ] ℂ) (h : B.Alg) : B.Alg →ₗ[ℂ] ℂ where
  toFun a := (ω h)⁻¹ * ω (h * a)
  map_add' a b := by rw [mul_add, map_add, mul_add]
  map_smul' c a := by simp only [mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply]; ring

theorem doobExpect_one {ω : B.Alg →ₚ[ℂ] ℂ} {h : B.Alg} (hne : ω h ≠ 0) :
    doobExpect ω h 1 = 1 := by
  change (ω h)⁻¹ * ω (h * 1) = 1
  rw [mul_one, inv_mul_cancel₀ hne]

/-- If `ω` is `L`-invariant and `h` is right-invertible, then `doobExpect ω h` is invariant under
`doobSim L h`. -/
theorem doobExpect_invariant_doobSim {ω : B.Alg →ₚ[ℂ] ℂ} {L Hinv : B.Alg →L[ℂ] B.Alg}
    {h : B.Alg} (hωL : (posMapCLM ω).comp L = posMapCLM ω)
    (hL : Hinv.comp (leftMulCLM h) = 1) (hR : (leftMulCLM h).comp Hinv = 1) :
    (doobExpect ω h).comp (doobSim L h).toLinearMap = doobExpect ω h := by
  rcases ringInverse_eq_of_invOp hL hR with ⟨hinv, _, hgR⟩
  have hωL' : ∀ x : B.Alg, ω (L x) = ω x := fun x ↦
    congrArg (fun T : B.Alg →L[ℂ] ℂ ↦ T x) hωL
  ext a
  change (ω h)⁻¹ * ω (h * (Ring.inverse h * L (h * a))) = (ω h)⁻¹ * ω (h * a)
  rw [hinv, ← mul_assoc, hgR, one_mul, hωL']

end DoobTransform

section SchurComplement

/-- Projection-operator Schur complement (Kron reduction) of `L` onto the kept subspace of a
linear projection `E`, given a complement-block inverse `Dinv` of `(1 - E) ∘ L ∘ (1 - E)`. -/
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

/-- Kron reduction of a conservative generator (`L 1 = 0`) is conservative on the kept block. -/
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

section ConductanceAndKigami

/-- Branch conductance `-(ω (E (L (E 1)))).re` extracted from `(ω, L, E)`. -/
noncomputable def effConductance (ω : B.Alg →ₚ[ℂ] ℂ) (L E : B.Alg →L[ℂ] B.Alg) : ℝ :=
  -(ω (E (L (E 1)))).re

/-- Conductance of the Schur-reduced generator on `E` equals the kept-block response of `L` on the
Schur harmonic extension of `1`. -/
theorem effConductance_schurProj_eq (ω : B.Alg →ₚ[ℂ] ℂ) {E : B.Alg →L[ℂ] B.Alg}
    (hE : E.comp (1 - E) = 0) (L Dinv : B.Alg →L[ℂ] B.Alg) :
    effConductance ω (schurProj E L Dinv) E =
      -(ω (E (L (schurHarmonicExt E L Dinv 1)))).re := by
  have hE' : ∀ y : B.Alg, E (E y) = E y := fun y ↦ by
    have h0 : E (y - E y) = 0 := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hE
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  have hred := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T 1) (schurHarmonicExt_reduced E L Dinv)
  change E (L (schurHarmonicExt E L Dinv 1)) = schurProj E L Dinv 1 at hred
  dsimp only [effConductance]
  rw [hred]
  congr 3
  change E (E (L (E (E 1))) - E (L ((1 - E) (Dinv ((1 - E) (L (E (E 1)))))))) =
    E (L (E 1)) - E (L ((1 - E) (Dinv ((1 - E) (L (E 1))))))
  rw [map_sub, hE', hE', hE']

/-- Resistance scaling factor extracted from one Schur decimation step. -/
noncomputable def resScaleFactor (ω : B.Alg →ₚ[ℂ] ℂ) (L Dinv E : B.Alg →L[ℂ] B.Alg) : ℝ :=
  effConductance ω L E / effConductance ω (schurProj E L Dinv) E

/-- Kigami resistance dimension `log μ / log ρ` with transfer factor `μ = (ω (T 1)).re` and
resistance scaling `ρ = resScaleFactor ω L Dinv E`. -/
noncomputable def kigamiResDim (ω : B.Alg →ₚ[ℂ] ℂ) (T L Dinv E : B.Alg →L[ℂ] B.Alg) : ℝ :=
  Real.log (ω (T 1)).re / Real.log (resScaleFactor ω L Dinv E)

/-- Kigami resistance-to-walk-dimension ratio `log μ / (log μ + log ρ)`. -/
noncomputable def kigamiWalkRatio (ω : B.Alg →ₚ[ℂ] ℂ) (T L Dinv E : B.Alg →L[ℂ] B.Alg) : ℝ :=
  Real.log (ω (T 1)).re /
    (Real.log (ω (T 1)).re + Real.log (resScaleFactor ω L Dinv E))

/-- Kigami walk-ratio identity `kigamiWalkRatio * (kigamiResDim + 1) = kigamiResDim`. -/
theorem kigamiWalkRatio_eq_resDim (ω : B.Alg →ₚ[ℂ] ℂ) (T L Dinv E : B.Alg →L[ℂ] B.Alg)
    (hρ : 1 < resScaleFactor ω L Dinv E) (hμ : 1 < (ω (T 1)).re) :
    kigamiWalkRatio ω T L Dinv E * (kigamiResDim ω T L Dinv E + 1) =
      kigamiResDim ω T L Dinv E := by
  have hlogρ : 0 < Real.log (resScaleFactor ω L Dinv E) := Real.log_pos hρ
  have hlogμ : 0 < Real.log (ω (T 1)).re := Real.log_pos hμ
  have hsum : Real.log (ω (T 1)).re +
      Real.log (resScaleFactor ω L Dinv E) ≠ 0 := (add_pos hlogμ hlogρ).ne'
  dsimp only [kigamiWalkRatio, kigamiResDim]
  field_simp [hlogρ.ne', hsum]

end ConductanceAndKigami

section CarreDuChampMetric

/-- Quadratic carré du champ `L (x* x) - x* L x - L (x*) x` of a bounded linear operator `L`. -/
def genCarreDuChamp (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : B.Alg :=
  L (star x * x) - star x * L x - L (star x) * x

/-- State-evaluated diffusion metric `ω (genCarreDuChamp L x)`. -/
def diffMetric (ω : B.Alg →ₚ[ℂ] ℂ) (L : B.Alg →L[ℂ] B.Alg) (x : B.Alg) : ℂ :=
  ω (genCarreDuChamp L x)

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

/-- Kadison-Schwarz splitting of `genCarreDuChamp (Φ - 1) x` for a `*-preserving` bounded linear
operator `Φ`. -/
theorem genCarreDuChamp_sub_one_eq_kadison_schwarz {Φ : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hΦstar : Φ (star x) = star (Φ x)) :
    genCarreDuChamp (Φ - 1) x =
      (Φ (star x * x) - Φ (star x) * Φ x) + star (Φ x - x) * (Φ x - x) := by
  unfold genCarreDuChamp
  simp only [sub_apply, one_apply_eq_self]
  rw [star_sub, ← hΦstar]
  noncomm_ring

/-- Operator positivity `0 ≤ genCarreDuChamp (Φ - 1) x` for any `*-preserving` Kadison-Schwarz
operator `Φ`. -/
theorem genCarreDuChamp_nonneg_of_kadison_schwarz {Φ : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hΦstar : Φ (star x) = star (Φ x))
    (hKS : Φ (star x) * Φ x ≤ Φ (star x * x)) :
    (0 : B.Alg) ≤ genCarreDuChamp (Φ - 1) x := by
  rw [genCarreDuChamp_sub_one_eq_kadison_schwarz hΦstar]
  exact add_nonneg (sub_nonneg.mpr hKS) (star_mul_self_nonneg (Φ x - x))

/-- State-level diffusion metric positivity `0 ≤ (diffMetric ω (Φ - 1) x).re` for any `*-preserving`
Kadison-Schwarz operator `Φ`. -/
theorem diffMetric_nonneg_of_kadison_schwarz (ω : B.Alg →ₚ[ℂ] ℂ) {Φ : B.Alg →L[ℂ] B.Alg}
    {x : B.Alg} (hΦstar : Φ (star x) = star (Φ x))
    (hKS : Φ (star x) * Φ x ≤ Φ (star x * x)) :
    0 ≤ (diffMetric ω (Φ - 1) x).re := by
  have hnn : (0 : B.Alg) ≤ genCarreDuChamp (Φ - 1) x :=
    genCarreDuChamp_nonneg_of_kadison_schwarz hΦstar hKS
  have hωnn : (0 : ℂ) ≤ ω (genCarreDuChamp (Φ - 1) x) := ω.map_nonneg hnn
  exact (Complex.nonneg_iff.mp hωnn).1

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

/-- For an `ω`-preserving conditional expectation `E` and step operator `Φ`, the step increment
`Φ x - x` of any adapted `E`-harmonic element (`E x = x`, `E (Φ x) = x`) is orthogonal to `x` in the
GNS inner product. -/
theorem harmonic_whitening_orthog (ω : B.Alg →ₚ[ℂ] ℂ) {E Φ : B.Alg →L[ℂ] B.Alg} {x : B.Alg}
    (hωE : (posMapCLM ω).comp E = posMapCLM ω)
    (hmod : E (star x * (Φ x - x)) = star x * E (Φ x - x))
    (hharm : E (Φ x) = x) (hEx : E x = x) :
    ω (star x * (Φ x - x)) = 0 := by
  have hωE' : ∀ y : B.Alg, ω (E y) = ω y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] ℂ ↦ T y) hωE
  rw [← hωE', hmod, map_sub, hharm, hEx, sub_self, mul_zero, map_zero]

/-- For a `*-endomorphism` step `α` and `ω`-preserving conditional expectation `E`, the expected
squared increment `ω (star (α x - x) * (α x - x))` of an adapted `E`-martingale element equals the
carré du champ diffusion metric `diffMetric ω (E ∘ α - 1) x`. -/
theorem martingale_increment_eq_diffMetric (ω : B.Alg →ₚ[ℂ] ℂ) {E : B.Alg →L[ℂ] B.Alg}
    (α : B.Alg →⋆ₐ[ℂ] B.Alg) {x : B.Alg}
    (hωE : (posMapCLM ω).comp E = posMapCLM ω)
    (hmodL : E (star x * (α x - x)) = star x * E (α x - x))
    (hmodR : E ((α (star x) - star x) * x) = E (α (star x) - star x) * x)
    (hharm : E (α x) = x) (hEx : E x = x)
    (hharmS : E (α (star x)) = star x) (hEsx : E (star x) = star x) :
    ω (star (α x - x) * (α x - x)) =
      diffMetric ω (E.comp (starAlgHomCLM α) - 1) x := by
  have hωE' : ∀ y : B.Alg, ω (E y) = ω y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] ℂ ↦ T y) hωE
  have hL0 : ω (star x * (α x - x)) = 0 := by
    rw [← hωE', hmodL, map_sub, hharm, hEx, sub_self, mul_zero, map_zero]
  have hR0 : ω ((α (star x) - star x) * x) = 0 := by
    rw [← hωE', hmodR, map_sub, hharmS, hEsx, sub_self, zero_mul, map_zero]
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
  rw [hid, map_sub, map_sub, hL0, hR0, sub_zero, sub_zero]
  unfold diffMetric
  rw [genCarreDuChamp_of_harmonic hLx hLsx]
  change ω (α (star x * x) - star x * x) = ω (E (α (star x * x)) - star x * x)
  rw [map_sub, map_sub, hωE']

end CarreDuChampMetric

section NonDiagonalAndMetricWitnesses

/-- On every `BoundedSystem`, there exists a transfer operator `T`, a nontrivial projection `P`, a
nonzero off-diagonal transition `e` annihilated by `T`, and a non-diagonal invertible Doob gauge `h`
failing to commute with `P` whose unital Doob transform `doobNormSim T h` maps `e` to a nonzero
element. -/
theorem exists_nondiag_doobNormSim :
    ∃ (T : B.Alg →L[ℂ] B.Alg) (e : B.Alg),
      IsProjection (e * star e) ∧ IsProjection (star e * e) ∧
      e * star e + star e * e = 1 ∧ e ≠ 0 ∧
      T e = 0 ∧
      Ring.inverse (1 + star e) * (1 + star e) = 1 ∧
      (1 + star e) * Ring.inverse (1 + star e) = 1 ∧
      Ring.inverse (T (1 + star e)) * T (1 + star e) = 1 ∧
      T (1 + star e) * Ring.inverse (T (1 + star e)) = 1 ∧
      ¬ Commute (1 + star e) (e * star e) ∧
      doobNormSim T (1 + star e) 1 = 1 ∧
      doobNormSim T (1 + star e) e ≠ 0 := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, _⟩
  have h12 : star s₁ * s₂ = 0 := by
    have hsq : star (star s₁ * s₂) * (star s₁ * s₂) = 0 := by
      have hP1 : s₁ * star s₁ = 1 - s₂ * star s₂ := eq_sub_of_add_eq hsum
      calc star (star s₁ * s₂) * (star s₁ * s₂)
          = star s₂ * (s₁ * star s₁) * s₂ := by simp only [star_mul, star_star, mul_assoc]
        _ = star s₂ * (1 - s₂ * star s₂) * s₂ := by rw [hP1]
        _ = star s₂ * s₂ - (star s₂ * s₂) * (star s₂ * s₂) := by
            rw [mul_sub, sub_mul, mul_one]; simp only [mul_assoc]
        _ = 0 := by rw [h2, mul_one, sub_self]
    have hnorm : ‖star s₁ * s₂‖ * ‖star s₁ * s₂‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, hsq, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12
    simpa only [star_mul, star_star, star_zero] using h
  let P : B.Alg := s₁ * star s₁
  let Q : B.Alg := s₂ * star s₂
  let e : B.Alg := s₁ * star s₂
  let v : B.Alg := s₁ * star s₂ + s₂ * star s₁
  let T : B.Alg →L[ℂ] B.Alg :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ star s₁ * x * s₁ + star s₂ * x * s₂
        map_add' := fun x y ↦ by simp only [mul_add, add_mul]; abel
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add] }
      (‖star s₁‖ * ‖s₁‖ + ‖star s₂‖ * ‖s₂‖)
      fun x ↦ by
        have ha : ‖star s₁ * x * s₁‖ ≤ ‖star s₁‖ * ‖s₁‖ * ‖x‖ := by
          calc ‖star s₁ * x * s₁‖ ≤ ‖star s₁ * x‖ * ‖s₁‖ := norm_mul_le _ _
            _ ≤ (‖star s₁‖ * ‖x‖) * ‖s₁‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ = ‖star s₁‖ * ‖s₁‖ * ‖x‖ := by ring
        have hb : ‖star s₂ * x * s₂‖ ≤ ‖star s₂‖ * ‖s₂‖ * ‖x‖ := by
          calc ‖star s₂ * x * s₂‖ ≤ ‖star s₂ * x‖ * ‖s₂‖ := norm_mul_le _ _
            _ ≤ (‖star s₂‖ * ‖x‖) * ‖s₂‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ = ‖star s₂‖ * ‖s₂‖ * ‖x‖ := by ring
        calc ‖star s₁ * x * s₁ + star s₂ * x * s₂‖
            ≤ ‖star s₁ * x * s₁‖ + ‖star s₂ * x * s₂‖ := norm_add_le _ _
          _ ≤ ‖star s₁‖ * ‖s₁‖ * ‖x‖ + ‖star s₂‖ * ‖s₂‖ * ‖x‖ := add_le_add ha hb
          _ = (‖star s₁‖ * ‖s₁‖ + ‖star s₂‖ * ‖s₂‖) * ‖x‖ := by ring
  have hP : IsProjection P :=
    ⟨by
      rw [star_mul, star_star]
      calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = P := by rw [h1, mul_one],
     by change star (s₁ * star s₁) = _; rw [star_mul, star_star]⟩
  have hQeq : 1 - P = Q := by change 1 - s₁ * star s₁ = s₂ * star s₂; rw [← hsum]; abel
  have he_ne : e ≠ 0 := by
    intro h0
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) h0
    simp only [e, mul_zero, zero_mul] at h
    have heq : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, h2, mul_one]
    rw [heq] at h; exact one_ne_zero h
  have hPe : P * e = e := by
    calc (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = e := by rw [h1, mul_one]
  have heQ : e * (1 - P) = e := by
    rw [hQeq]
    calc (s₁ * star s₂) * (s₂ * star s₂) = s₁ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = e := by rw [h2, mul_one]
  have hTe : T e = 0 := by
    change star s₁ * (s₁ * star s₂) * s₁ + star s₂ * (s₁ * star s₂) * s₂ = 0
    have ha : star s₁ * (s₁ * star s₂) * s₁ = 0 := by
      calc star s₁ * (s₁ * star s₂) * s₁ = (star s₁ * s₁) * (star s₂ * s₁) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero]
    have hb : star s₂ * (s₁ * star s₂) * s₂ = 0 := by
      calc star s₂ * (s₁ * star s₂) * s₂ = (star s₂ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ha, hb, add_zero]
  have hQ : IsProjection Q :=
    ⟨by rw [star_mul, star_star]
        calc (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by
              simp only [mul_assoc]
          _ = Q := by rw [h2, mul_one],
     by change star (s₂ * star s₂) = _; rw [star_mul, star_star]⟩
  have hP_eq : e * star e = P := by
    dsimp only [e, P]
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (star s₂), h2, one_mul]
  have hQ_eq : star e * e = Q := by
    dsimp only [e, Q]
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (star s₁), h1, one_mul]
  have hse_sq : star e * star e = 0 := by
    dsimp only [e]; rw [star_mul, star_star]
    calc s₂ * star s₁ * (s₂ * star s₁) = s₂ * (star s₁ * s₂) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  let h : B.Alg := 1 + star e
  let g : B.Alg := 1 - star e
  have hgL : g * h = 1 := by
    dsimp only [g, h]; rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hse_sq]; abel
  have hgR : h * g = 1 := by
    dsimp only [g, h]; rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hse_sq]; abel
  have hinv_h : Ring.inverse h = g := Ring.inverse_unit ⟨h, g, hgR, hgL⟩
  have hTse : T (star e) = 0 := by
    dsimp only [e]; rw [star_mul, star_star]
    change star s₁ * (s₂ * star s₁) * s₁ + star s₂ * (s₂ * star s₁) * s₂ = 0
    have ha : star s₁ * (s₂ * star s₁) * s₁ = 0 := by
      calc star s₁ * (s₂ * star s₁) * s₁ = (star s₁ * s₂) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    have hb : star s₂ * (s₂ * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₂ * star s₁) * s₂ = (star s₂ * s₂) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero]
    rw [ha, hb, add_zero]
  have hT1 : T 1 = (2 : ℂ) • (1 : B.Alg) := by
    change star s₁ * 1 * s₁ + star s₂ * 1 * s₂ = (2 : ℂ) • (1 : B.Alg)
    rw [mul_one, mul_one, h1, h2, two_smul]
  have hTh : T h = (2 : ℂ) • (1 : B.Alg) := by
    dsimp only [h]; rw [map_add, hT1, hTse, add_zero]
  let gT : B.Alg := ((2 : ℂ)⁻¹) • (1 : B.Alg)
  have hgTL : gT * T h = 1 := by
    rw [hTh]; dsimp only [gT]
    rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hgTR : T h * gT = 1 := by
    rw [hTh]; dsimp only [gT]
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hinv_Th : Ring.inverse (T h) = gT := Ring.inverse_unit ⟨T h, gT, hgTR, hgTL⟩
  have hnot_comm : ¬ Commute h P := by
    intro hc
    have hseP : star e * P = star e := by
      have h1' := congrArg star hPe; rwa [star_mul, hP.2.star_eq] at h1'
    have hPse : P * star e = 0 := by
      have h1' : e * P = 0 := by
        rw [← heQ, mul_assoc, sub_mul, one_mul,
          (show P * P = P by simpa only [hP.2.star_eq] using hP.1), sub_self, mul_zero]
      have h2' := congrArg star h1'
      rwa [star_mul, hP.2.star_eq, star_zero] at h2'
    have heq := hc.eq
    dsimp only [h] at heq
    rw [add_mul, mul_add, one_mul, mul_one, hseP, hPse, add_zero] at heq
    have hse0 : star e = 0 := by
      have h1' := congrArg (· - P) heq
      simpa only [add_sub_cancel_left, sub_self] using h1'
    exact he_ne (by simpa only [star_star, star_zero] using congrArg star hse0)
  have hhe : h * e = e + Q := by
    dsimp only [h]; rw [add_mul, one_mul, hQ_eq]
  have hTQ : T Q = 1 := by
    change star s₁ * (s₂ * star s₂) * s₁ + star s₂ * (s₂ * star s₂) * s₂ = 1
    have ha : star s₁ * (s₂ * star s₂) * s₁ = 0 := by
      calc star s₁ * (s₂ * star s₂) * s₁ = (star s₁ * s₂) * (star s₂ * s₁) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, zero_mul]
    have hb : star s₂ * (s₂ * star s₂) * s₂ = 1 := by
      calc star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one]
    rw [ha, hb, zero_add]
  have hdn_e : doobNormSim T h e = ((2 : ℂ)⁻¹) • (1 : B.Alg) := by
    change Ring.inverse (T h) * T (h * e) = _
    rw [hinv_Th, hhe, map_add, hTe, zero_add, hTQ, mul_one]
  refine ⟨T, e, ?_, ?_, ?_, he_ne, hTe,
    by rw [hinv_h]; exact hgL, by rw [hinv_h]; exact hgR,
    by rw [hinv_Th]; exact hgTL, by rw [hinv_Th]; exact hgTR,
    ?_, (by change Ring.inverse (T h) * T (h * 1) = 1; rw [mul_one, hinv_Th, hgTL]), ?_⟩
  · rwa [hP_eq]
  · rwa [hQ_eq]
  · rw [hP_eq, hQ_eq]; exact hsum
  · rwa [hP_eq]
  · rw [hdn_e]
    intro h0
    have h1' := congrArg ((2 : ℂ) • ·) h0
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at h1'
    exact one_ne_zero h1'

/-- Every `BoundedSystem` admits a faithful state `ω`, a unital Kadison-Schwarz Cuntz transfer
operator `P` with conservative generator `L = P - 1`, an invertible Doob gauge `h`, and an element
`x` with positive diffusion metric and nontrivial Doob deformation. -/
theorem exists_doob_diffMetric_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (P L : B.Alg →L[ℂ] B.Alg) (x : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      Ring.inverse (1 + star x) * (1 + star x) = 1 ∧
      (1 + star x) * Ring.inverse (1 + star x) = 1 ∧
      P 1 = 1 ∧ L = P - 1 ∧
      L 1 = 0 ∧
      doobGen L (1 + star x) 1 = 0 ∧
      (doobNormSim P (1 + star x) - 1) 1 = 0 ∧
      (0 : B.Alg) ≤ genCarreDuChamp L x ∧
      0 < (diffMetric ω L x).re ∧
      doobGen L (1 + star x) ≠ L ∧
      doobNormSim P (1 + star x) - 1 ≠ L := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, hgen⟩
  have h12 : star s₁ * s₂ = 0 := by
    have hsq : star (star s₁ * s₂) * (star s₁ * s₂) = 0 := by
      have hP1 : s₁ * star s₁ = 1 - s₂ * star s₂ := eq_sub_of_add_eq hsum
      calc star (star s₁ * s₂) * (star s₁ * s₂)
          = star s₂ * (s₁ * star s₁) * s₂ := by simp only [star_mul, star_star, mul_assoc]
        _ = star s₂ * (1 - s₂ * star s₂) * s₂ := by rw [hP1]
        _ = star s₂ * s₂ - (star s₂ * s₂) * (star s₂ * s₂) := by
            rw [mul_sub, sub_mul, mul_one]; simp only [mul_assoc]
        _ = 0 := by rw [h2, mul_one, sub_self]
    have hnorm : ‖star s₁ * s₂‖ * ‖star s₁ * s₂‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, hsq, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12
    simpa only [star_mul, star_star, star_zero] using h
  have hconj_nn : ∀ (t x : B.Alg), (0 : B.Alg) ≤ x → (0 : B.Alg) ≤ star t * x * t :=
    fun t x hx ↦ by
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hx
      rcases hx with ⟨y, hy⟩
      have heq : star t * x * t = star (y * t) * (y * t) := by
        rw [hy, star_mul]; simp only [mul_assoc]
      rw [heq]; exact star_mul_self_nonneg _
  have hhalf_nn : ∀ {x : B.Alg}, (0 : B.Alg) ≤ x → (0 : B.Alg) ≤ ((1 / 2 : ℝ) : ℂ) • x :=
    fun {x} hx ↦ by
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hx
      rcases hx with ⟨y, hy⟩
      have heq : ((1 / 2 : ℝ) : ℂ) • x =
          star (((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • y) *
            (((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • y) := by
        rw [hy, star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [heq]; exact star_mul_self_nonneg _
  let E2 : B.Alg →ₚ[ℂ] B.Alg :=
    { toLinearMap :=
        { toFun := fun x ↦ ((1 / 2 : ℝ) : ℂ) • (star s₁ * x * s₁ + star s₂ * x * s₂)
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, smul_add]; abel
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add]
            rw [smul_comm c, smul_comm c] }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hd : ((1 / 2 : ℝ) : ℂ) • (star s₁ * y * s₁ + star s₂ * y * s₂) -
            ((1 / 2 : ℝ) : ℂ) • (star s₁ * x * s₁ + star s₂ * x * s₂) =
            ((1 / 2 : ℝ) : ℂ) • (star s₁ * (y - x) * s₁ + star s₂ * (y - x) * s₂) := by
          simp only [mul_sub, sub_mul, ← smul_sub]; congr 1; abel
        exact sub_nonneg.mp (by
          rw [hd]; exact hhalf_nn (add_nonneg (hconj_nn s₁ _ hsub) (hconj_nn s₂ _ hsub))) }
  have hE2_1 : E2 1 = 1 := by
    change ((1 / 2 : ℝ) : ℂ) • (star s₁ * 1 * s₁ + star s₂ * 1 * s₂) = 1
    rw [mul_one, mul_one, h1, h2, ← two_smul ℂ (1 : B.Alg), smul_smul]; norm_num
  have hisom_norm : ∀ s : B.Alg, star s * s = 1 → ‖s‖ ≤ 1 := fun s hs ↦ by
    have hsq : ‖s‖ * ‖s‖ = 1 := by rw [← CStarRing.norm_star_mul_self, hs, norm_one]
    nlinarith [norm_nonneg s]
  have hE2_norm : ∀ x : B.Alg, ‖E2 x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    have hn1 : ‖s₁‖ ≤ 1 := hisom_norm s₁ h1
    have hn2 : ‖s₂‖ ≤ 1 := hisom_norm s₂ h2
    have hterm : ∀ s : B.Alg, ‖s‖ ≤ 1 → ‖star s * x * s‖ ≤ ‖x‖ := fun s hs ↦ by
      calc ‖star s * x * s‖ ≤ ‖star s * x‖ * ‖s‖ := norm_mul_le _ _
        _ ≤ (‖star s‖ * ‖x‖) * ‖s‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg s)
        _ = (‖s‖ * ‖s‖) * ‖x‖ := by rw [norm_star]; ring
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg s]) (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    rw [one_mul]
    change ‖((1 / 2 : ℝ) : ℂ) • (star s₁ * x * s₁ + star s₂ * x * s₂)‖ ≤ ‖x‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖star s₁ * x * s₁ + star s₂ * x * s₂‖
        ≤ (1 / 2 : ℝ) * (‖star s₁ * x * s₁‖ + ‖star s₂ * x * s₂‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (‖x‖ + ‖x‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hterm s₁ hn1) (hterm s₂ hn2)) (by norm_num)
      _ = ‖x‖ := by ring
  let E2_clm : B.Alg →L[ℂ] B.Alg := E2.toLinearMap.mkContinuous 1 hE2_norm
  have hE2_clm_norm : ‖E2_clm‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one hE2_norm
  obtain ⟨ω, hω1, hω_inv_eq⟩ :=
    exists_posMap_invariant_state (B := B) (Φ := E2) (M := E2_clm) rfl hE2_1 hE2_clm_norm
  have hω_inv : ∀ x : B.Alg, ω (E2 x) = ω x := fun x ↦
    congrArg (fun φ : B.Alg →L[ℂ] ℂ ↦ φ x) hω_inv_eq
  have hω_p1 : ω (s₁ * star s₁) = ((1 / 2 : ℝ) : ℂ) := by
    have h := hω_inv (s₁ * star s₁)
    change ω (((1 / 2 : ℝ) : ℂ) • (star s₁ * (s₁ * star s₁) * s₁ +
      star s₂ * (s₁ * star s₁) * s₂)) = ω (s₁ * star s₁) at h
    have ha : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    have hb : star s₂ * (s₁ * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ha, hb, add_zero, map_smul, hω1, smul_eq_mul, mul_one] at h; exact h.symm
  have hω_p2 : ω (s₂ * star s₂) = ((1 / 2 : ℝ) : ℂ) := by
    have hs : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by rw [← map_add, hsum, hω1]
    rw [hω_p1] at hs
    have : ω (s₂ * star s₂) = 1 - ((1 / 2 : ℝ) : ℂ) := eq_sub_of_add_eq' hs
    rw [this]; norm_num
  have hωeq : ω (s₁ * star s₁) = ω (s₂ * star s₂) := hω_p1.trans hω_p2.symm
  have hω1_ne : ω (s₁ * star s₁) ≠ 0 := by rw [hω_p1]; norm_num
  have hω_kms : ∀ x : B.Alg,
      ω (s₁ * star s₁) * ω (star s₁ * x * s₁) +
        ω (s₂ * star s₂) * ω (star s₂ * x * s₂) = ω x := by
    intro x
    have h := hω_inv x
    change ω (((1 / 2 : ℝ) : ℂ) • (star s₁ * x * s₁ + star s₂ * x * s₂)) = ω x at h
    rw [map_smul, map_add, smul_eq_mul, mul_add] at h
    rwa [hω_p1, hω_p2]
  have hgen' : ∀ S : StarSubalgebra ℂ B.Alg, IsClosed (S : Set B.Alg) →
      s₁ ∈ S → s₂ ∈ S → ∀ x : B.Alg, x ∈ S := by
    intro S hS hs1' hs2' x
    have hadj : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ S := by
      rw [StarAlgebra.adjoin_le_iff]; rintro y (rfl | rfl) <;> assumption
    have hcl := StarSubalgebra.topologicalClosure_minimal hadj hS
    rw [hgen] at hcl; exact hcl trivial
  have hfaith : IsFaithful ω := by
    intro x hx
    have h0 := isFaithful_of_two_fold_kms h1 h2 hsum hgen' ω hω1 hωeq hω_kms (star x * x)
      (star_mul_self_nonneg x) hx
    have hsq : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
  let P₁ : B.Alg := s₁ * star s₁
  let P₂ : B.Alg := s₂ * star s₂
  let x : B.Alg := s₁ * star s₂
  have hse_sq : star x * star x = 0 := by
    dsimp only [x]; rw [star_mul, star_star]
    calc s₂ * star s₁ * (s₂ * star s₁) = s₂ * (star s₁ * s₂) * star s₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  let h : B.Alg := 1 + star x
  let g : B.Alg := 1 - star x
  have hgL : g * h = 1 := by
    dsimp only [g, h]; rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hse_sq]; abel
  have hgR : h * g = 1 := by
    dsimp only [g, h]; rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hse_sq]; abel
  have hinv_h : Ring.inverse h = g := Ring.inverse_unit ⟨h, g, hgR, hgL⟩
  let P : B.Alg →L[ℂ] B.Alg :=
    LinearMap.mkContinuous
      { toFun := fun a ↦
          ω (s₁ * star s₁) • (star s₁ * a * s₁) + ω (s₂ * star s₂) • (star s₂ * a * s₂)
        map_add' := fun a b ↦ by simp only [mul_add, add_mul, smul_add]; abel
        map_smul' := fun c a ↦ by
          simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul,
            mul_comm c] }
      (‖ω (s₁ * star s₁)‖ * (‖star s₁‖ * ‖s₁‖) + ‖ω (s₂ * star s₂)‖ * (‖star s₂‖ * ‖s₂‖))
      fun a ↦ by
        have ha : ‖ω (s₁ * star s₁) • (star s₁ * a * s₁)‖ ≤
            ‖ω (s₁ * star s₁)‖ * (‖star s₁‖ * ‖s₁‖) * ‖a‖ := by
          calc ‖ω (s₁ * star s₁) • (star s₁ * a * s₁)‖
              = ‖ω (s₁ * star s₁)‖ * ‖star s₁ * a * s₁‖ := norm_smul _ _
            _ ≤ ‖ω (s₁ * star s₁)‖ * (‖star s₁ * a‖ * ‖s₁‖) :=
                mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ ‖ω (s₁ * star s₁)‖ * ((‖star s₁‖ * ‖a‖) * ‖s₁‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
            _ = ‖ω (s₁ * star s₁)‖ * (‖star s₁‖ * ‖s₁‖) * ‖a‖ := by ring
        have hb : ‖ω (s₂ * star s₂) • (star s₂ * a * s₂)‖ ≤
            ‖ω (s₂ * star s₂)‖ * (‖star s₂‖ * ‖s₂‖) * ‖a‖ := by
          calc ‖ω (s₂ * star s₂) • (star s₂ * a * s₂)‖
              = ‖ω (s₂ * star s₂)‖ * ‖star s₂ * a * s₂‖ := norm_smul _ _
            _ ≤ ‖ω (s₂ * star s₂)‖ * (‖star s₂ * a‖ * ‖s₂‖) :=
                mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ ‖ω (s₂ * star s₂)‖ * ((‖star s₂‖ * ‖a‖) * ‖s₂‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
            _ = ‖ω (s₂ * star s₂)‖ * (‖star s₂‖ * ‖s₂‖) * ‖a‖ := by ring
        calc ‖ω (s₁ * star s₁) • (star s₁ * a * s₁) + ω (s₂ * star s₂) • (star s₂ * a * s₂)‖
            ≤ ‖ω (s₁ * star s₁) • (star s₁ * a * s₁)‖ +
                ‖ω (s₂ * star s₂) • (star s₂ * a * s₂)‖ := norm_add_le _ _
          _ ≤ ‖ω (s₁ * star s₁)‖ * (‖star s₁‖ * ‖s₁‖) * ‖a‖ +
                ‖ω (s₂ * star s₂)‖ * (‖star s₂‖ * ‖s₂‖) * ‖a‖ := add_le_add ha hb
          _ = (‖ω (s₁ * star s₁)‖ * (‖star s₁‖ * ‖s₁‖) +
                ‖ω (s₂ * star s₂)‖ * (‖star s₂‖ * ‖s₂‖)) * ‖a‖ := by ring
  let L : B.Alg →L[ℂ] B.Alg := P - 1
  have hP1 : P 1 = 1 := by
    change ω (s₁ * star s₁) • (star s₁ * 1 * s₁) + ω (s₂ * star s₂) • (star s₂ * 1 * s₂) = 1
    rw [mul_one, h1, mul_one, h2, ← add_smul, ← map_add, hsum, hω1, one_smul]
  have hPstar : ∀ a : B.Alg, P (star a) = star (P a) := fun a ↦ by
    have hw_sa : ∀ t : B.Alg, star (ω (t * star t)) = ω (t * star t) := fun t ↦ by
      rw [← posMap_star ω, star_mul, star_star]
    change ω (s₁ * star s₁) • (star s₁ * star a * s₁) +
        ω (s₂ * star s₂) • (star s₂ * star a * s₂) =
      star (ω (s₁ * star s₁) • (star s₁ * a * s₁) + ω (s₂ * star s₂) • (star s₂ * a * s₂))
    simp only [star_add, star_smul, hw_sa, star_mul, star_star, mul_assoc]
  have hL1 : L 1 = 0 := by
    dsimp only [L]; rw [sub_apply, one_apply_eq_self, hP1, sub_self]
  have hPx : P x = 0 := by
    change ω (s₁ * star s₁) • (star s₁ * (s₁ * star s₂) * s₁) +
      ω (s₂ * star s₂) • (star s₂ * (s₁ * star s₂) * s₂) = 0
    have ht1 : star s₁ * (s₁ * star s₂) * s₁ = 0 := by rw [← mul_assoc, h1, one_mul, h21]
    have ht2 : star s₂ * (s₁ * star s₂) * s₂ = 0 := by rw [← mul_assoc, h21, zero_mul, zero_mul]
    rw [ht1, ht2, smul_zero, smul_zero, add_zero]
  have hPstarx : P (star x) = 0 := by rw [hPstar, hPx, star_zero]
  have hPh : P h = 1 := by
    dsimp only [h]; rw [map_add, hP1, hPstarx, add_zero]
  have hinv_Ph : Ring.inverse (P h) = 1 := by rw [hPh, Ring.inverse_one]
  have hdoobNorm1 : (doobNormSim P h - 1) 1 = 0 := by
    rw [sub_apply, one_apply_eq_self,
      (show doobNormSim P h 1 = 1 by
        change Ring.inverse (P h) * P (h * 1) = 1; rw [mul_one, hinv_Ph, hPh, one_mul]), sub_self]
  have hstarx_x : star x * x = P₂ := by
    dsimp only [x, P₂]
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (star s₁), h1, one_mul]
  have hPP2 : P P₂ = ω P₂ • (1 : B.Alg) := by
    change ω (s₁ * star s₁) • (star s₁ * (s₂ * star s₂) * s₁) +
      ω (s₂ * star s₂) • (star s₂ * (s₂ * star s₂) * s₂) = ω P₂ • 1
    have ht1 : star s₁ * (s₂ * star s₂) * s₁ = 0 := by rw [← mul_assoc, h12, zero_mul, zero_mul]
    have ht2 : star s₂ * (s₂ * star s₂) * s₂ = 1 := by rw [← mul_assoc, h2, one_mul, h2]
    rw [ht1, ht2, smul_zero, zero_add]
  have hLx : L x = -x := by
    dsimp only [L]; rw [sub_apply, one_apply_eq_self, hPx, zero_sub]
  have hLstarx : L (star x) = -star x := by
    dsimp only [L]; rw [sub_apply, one_apply_eq_self, hPstarx, zero_sub]
  have hLP2 : L P₂ = ω P₂ • (1 : B.Alg) - P₂ := by
    dsimp only [L]; rw [sub_apply, one_apply_eq_self, hPP2]
  have hcdc_eq : genCarreDuChamp L x = ω P₂ • (1 : B.Alg) + P₂ := by
    unfold genCarreDuChamp
    rw [hstarx_x, hLP2, hLx, hLstarx, mul_neg, neg_mul, hstarx_x]
    abel
  have hωP2_sum : ω P₂ + ω P₂ = 1 := by
    have hsumω : ω P₁ + ω P₂ = 1 := by
      dsimp only [P₁, P₂]; rw [← map_add, hsum, hω1]
    rwa [hωeq] at hsumω
  have hmetric_one : diffMetric ω L x = 1 := by
    unfold diffMetric
    rw [hcdc_eq, map_add, map_smul, hω1, smul_eq_mul, mul_one, hωP2_sum]
  have hmetric_pos : 0 < (diffMetric ω L x).re := by
    rw [hmetric_one, Complex.one_re]; exact zero_lt_one
  have hcdc_nn : (0 : B.Alg) ≤ genCarreDuChamp L x := by
    rw [hcdc_eq, show ω P₂ = ((1 / 2 : ℝ) : ℂ) from hω_p2]
    have hP2_nn : (0 : B.Alg) ≤ P₂ := by
      have : P₂ = star (star s₂) * star s₂ := by rw [star_star]
      rw [this]; exact star_mul_self_nonneg _
    exact add_nonneg (hhalf_nn (by
      have : (1 : B.Alg) = star (1 : B.Alg) * 1 := by simp
      rw [this]; exact star_mul_self_nonneg _)) hP2_nn
  have hωP2_ne : ω P₂ ≠ 0 := by dsimp only [P₂]; rwa [← hωeq]
  have hmul_hx : h * x = x + P₂ := by
    dsimp only [h]; rw [add_mul, one_mul, hstarx_x]
  have hPhx : P (h * x) = ω P₂ • (1 : B.Alg) := by
    rw [hmul_hx, map_add, hPx, zero_add, hPP2]
  have hdoobNorm_ne : doobNormSim P h - 1 ≠ L := by
    intro heq
    have hx := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) heq
    change Ring.inverse (P h) * P (h * x) - x = L x at hx
    rw [hinv_Ph, one_mul, hPhx, hLx] at hx
    have h0 : ω P₂ • (1 : B.Alg) = 0 := by
      have hsub := congrArg (· + x) hx
      simpa only [sub_add_cancel, neg_add_cancel] using hsub
    exact one_ne_zero ((smul_eq_zero.mp h0).resolve_left hωP2_ne)
  have hdoobGen_ne : doobGen L h ≠ L := by
    intro heq
    have hx := congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) heq
    have hLh : L h = 1 - h := by dsimp only [L]; rw [sub_apply, one_apply_eq_self, hPh]
    have hLhx : L (h * x) = P (h * x) - h * x := by
      dsimp only [L]; rw [sub_apply, one_apply_eq_self]
    change Ring.inverse h * L (h * x) - Ring.inverse h * L h * x = L x at hx
    rw [hinv_h, hLhx, hLh, hLx] at hx
    have hmul_h := congrArg (h * ·) hx
    have hleft : h * (g * (P (h * x) - h * x) - g * (1 - h) * x) = P (h * x) - x := by
      calc h * (g * (P (h * x) - h * x) - g * (1 - h) * x)
          = (h * g) * (P (h * x) - h * x) - ((h * g) * (1 - h)) * x := by
            rw [mul_sub, ← mul_assoc h g, ← mul_assoc h (g * (1 - h)), ← mul_assoc h g]
        _ = (P (h * x) - h * x) - (1 - h) * x := by rw [hgR, one_mul, one_mul]
        _ = P (h * x) - x := by rw [sub_mul, one_mul]; abel
    rw [hleft, mul_neg] at hmul_h
    have hP_eq : P (h * x) = -P₂ := by
      have h1' := congrArg (· + x) hmul_h
      rw [sub_add_cancel] at h1'
      rw [h1', hmul_hx]; abel
    have hω_eq := congrArg (fun z : B.Alg ↦ ω z) hP_eq
    rw [hPhx, map_smul, hω1, smul_eq_mul, mul_one, map_neg] at hω_eq
    have h1' := congrArg (· + ω P₂) hω_eq
    rw [neg_add_cancel, hωP2_sum] at h1'
    exact one_ne_zero h1'
  exact ⟨ω, P, L, x, hω1, hfaith, by rw [hinv_h]; exact hgL, by rw [hinv_h]; exact hgR,
    hP1, rfl, hL1, doobGen_one L h, hdoobNorm1, hcdc_nn, hmetric_pos, hdoobGen_ne, hdoobNorm_ne⟩

end NonDiagonalAndMetricWitnesses

end BoundedSystem
