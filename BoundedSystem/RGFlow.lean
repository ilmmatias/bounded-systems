module

public import BoundedSystem.States

/-!
This module develops renormalization-group (RG) coarse-graining, fixed-point states, scale metrics,
interscale correlations, and modular automorphisms for any `BoundedSystem`:

- State pullback `rgPullback L ψ` along a positive linear map `L : B.Alg →ₚ[ℂ] B.Alg`, composition
  `rgComp L M`, and existence of normalized `L`-invariant RG fixed states (`exists_rg_fixed_state`).
- RG-amplified orbit `rgAmpOrbit`, Lipschitz seminorm `rgLipNorm`, and pseudometric `rgScaleDist`
  obeying symmetry, triangle inequality, and norm bounds, together with an anisotropic witness
  (`exists_anisotropic_rg_scale_metric_witness`).
- Interscale covariance `scaleCov`, asymmetric RG flow witness
  (`exists_asymmetric_rg_flow_witness`), nontrivial modular automorphism witness
  (`exists_modular_aut_witness`), interscale correlation witness
  (`exists_interscale_correlated_rg_witness`), and scale-endomorphism flow witness
  (`exists_scale_endomorphism_flow_witness`).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

universe u

namespace BoundedSystem

section RGPrivateHelpers

variable {B : BoundedSystem.{u}}

private theorem proj_nonneg {P : B.Alg} (hP : IsProjection P) : (0 : B.Alg) ≤ P := by
  rw [← hP.1]; exact star_mul_self_nonneg P

private theorem proj_state_re (ω : B.Alg →ₚ[ℂ] ℂ) {P : B.Alg} (hP : IsProjection P) :
    ω P = ((ω P).re : ℂ) := by
  have hnn := posMap_nonneg ω (proj_nonneg hP)
  exact Complex.ext rfl (Complex.nonneg_iff.mp hnn).2.symm

end RGPrivateHelpers

section RGCore

variable (B : BoundedSystem.{u})

/-- Pullback of a positive linear functional `ψ` along a positive linear map `L`. -/
noncomputable def rgPullback (L : B.Alg →ₚ[ℂ] B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) : B.Alg →ₚ[ℂ] ℂ where
  toLinearMap := ψ.toLinearMap.comp L.toLinearMap
  monotone' := fun _ _ hxy ↦ ψ.monotone (L.monotone hxy)

@[simp]
theorem rgPullback_apply (L : B.Alg →ₚ[ℂ] B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    B.rgPullback L ψ x = ψ (L x) :=
  rfl

theorem rgPullback_one {L : B.Alg →ₚ[ℂ] B.Alg} {ψ : B.Alg →ₚ[ℂ] ℂ}
    (hL : L 1 = 1) (hψ : ψ 1 = 1) : B.rgPullback L ψ 1 = 1 := by
  rw [rgPullback_apply, hL, hψ]

/-- Composition of two positive linear maps `L` and `M` on `B.Alg`. -/
noncomputable def rgComp (L M : B.Alg →ₚ[ℂ] B.Alg) : B.Alg →ₚ[ℂ] B.Alg where
  toLinearMap := L.toLinearMap.comp M.toLinearMap
  monotone' := fun _ _ hxy ↦ L.monotone (M.monotone hxy)

@[simp]
theorem rgComp_apply (L M : B.Alg →ₚ[ℂ] B.Alg) (x : B.Alg) :
    B.rgComp L M x = L (M x) :=
  rfl

theorem rgPullback_comp (L M : B.Alg →ₚ[ℂ] B.Alg) (ψ : B.Alg →ₚ[ℂ] ℂ) :
    B.rgPullback (B.rgComp L M) ψ = B.rgPullback M (B.rgPullback L ψ) :=
  rfl

/-- Every unital positive map `L : B.Alg →ₚ[ℂ] B.Alg` admits a normalized RG fixed state `ω`
satisfying `B.rgPullback L ω = ω`. -/
theorem exists_rg_fixed_state {L : B.Alg →ₚ[ℂ] B.Alg} {M : B.Alg →L[ℂ] B.Alg}
    (hM_eq : M.toLinearMap = L.toLinearMap) (hL : L 1 = 1) (hM_le : ‖M‖ ≤ 1) :
    ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧ B.rgPullback L ω = ω := by
  obtain ⟨ω, hω1, hinv⟩ := exists_posMap_invariant_state hM_eq hL hM_le
  refine ⟨ω, hω1, ?_⟩
  ext x
  have h1 : ω (M x) = ω x := congrArg (fun f : StrongDual ℂ B.Alg ↦ f x) hinv
  have h2 : M x = L x := congrArg (fun f : B.Alg →ₗ[ℂ] B.Alg ↦ f x) hM_eq
  change ω (L x) = ω x
  rwa [← h2]

end RGCore

section RGScaleMetric

variable (B : BoundedSystem.{u})

/-- Least subset of `B.Alg` containing `x - ω x • 1` and closed under a rescaled RG operator
`T : B.Alg →L[ℂ] B.Alg`. -/
def rgAmpOrbit (T : B.Alg →L[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : Set B.Alg :=
  { y : B.Alg |
    ∀ S : Set B.Alg,
      x - ω x • (1 : B.Alg) ∈ S →
      (∀ z ∈ S, T z ∈ S) →
      y ∈ S }

/-- RG-amplified GNS Lipschitz seminorm `sup_{y ∈ rgAmpOrbit T ω x} √(ω (star y * y)).re`. -/
noncomputable def rgLipNorm (T : B.Alg →L[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) : ENNReal :=
  ⨆ y : B.Alg, ⨆ (_ : y ∈ B.rgAmpOrbit T ω x), ENNReal.ofReal (Real.sqrt (ω (star y * y)).re)

/-- RG scale pseudometric between states `φ` and `ψ` induced by `(T, ω)`. -/
noncomputable def rgScaleDist (T : B.Alg →L[ℂ] B.Alg) (ω φ ψ : B.Alg →ₚ[ℂ] ℂ) : ENNReal :=
  ⨆ x : B.Alg, ENNReal.ofReal ‖φ x - ψ x‖ / B.rgLipNorm T ω x

theorem centered_mem_rgAmpOrbit (T : B.Alg →L[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    x - ω x • (1 : B.Alg) ∈ B.rgAmpOrbit T ω x :=
  fun _ hx _ ↦ hx

theorem norm_centered_le_rgLipNorm (T : B.Alg →L[ℂ] B.Alg) (ω : B.Alg →ₚ[ℂ] ℂ) (x : B.Alg) :
    ENNReal.ofReal (Real.sqrt (ω (star (x - ω x • (1 : B.Alg)) * (x - ω x • (1 : B.Alg)))).re) ≤
      B.rgLipNorm T ω x :=
  le_iSup₂_of_le (x - ω x • (1 : B.Alg)) (B.centered_mem_rgAmpOrbit T ω x) le_rfl

theorem rgLipNorm_one {T : B.Alg →L[ℂ] B.Alg} {ω : B.Alg →ₚ[ℂ] ℂ}
    (hω : ω 1 = 1) : B.rgLipNorm T ω 1 = 0 := by
  have hsub : ∀ y ∈ B.rgAmpOrbit T ω 1, y = 0 := by
    intro y hy
    refine hy {0} ?_ ?_
    · simp [hω]
    · intro z hz
      simp [Set.mem_singleton_iff.mp hz]
  refine le_antisymm ?_ zero_le
  refine iSup₂_le fun y hy ↦ ?_
  have hy0 : y = 0 := hsub y hy
  simp [hy0]

theorem rgScaleDist_self (T : B.Alg →L[ℂ] B.Alg) (ω φ : B.Alg →ₚ[ℂ] ℂ) :
    B.rgScaleDist T ω φ φ = 0 := by
  simp [rgScaleDist]

theorem rgScaleDist_symm (T : B.Alg →L[ℂ] B.Alg) (ω φ ψ : B.Alg →ₚ[ℂ] ℂ) :
    B.rgScaleDist T ω φ ψ = B.rgScaleDist T ω ψ φ := by
  unfold rgScaleDist
  refine iSup_congr fun x ↦ ?_
  rw [norm_sub_rev]

theorem rgScaleDist_triangle (T : B.Alg →L[ℂ] B.Alg) (ω φ ψ χ : B.Alg →ₚ[ℂ] ℂ) :
    B.rgScaleDist T ω φ χ ≤ B.rgScaleDist T ω φ ψ + B.rgScaleDist T ω ψ χ := by
  unfold rgScaleDist
  refine iSup_le fun x ↦ ?_
  have htri : ‖φ x - χ x‖ ≤ ‖φ x - ψ x‖ + ‖ψ x - χ x‖ := by
    have h : φ x - χ x = (φ x - ψ x) + (ψ x - χ x) := by abel
    rw [h]
    exact norm_add_le _ _
  calc ENNReal.ofReal ‖φ x - χ x‖ / B.rgLipNorm T ω x
      ≤ ENNReal.ofReal (‖φ x - ψ x‖ + ‖ψ x - χ x‖) / B.rgLipNorm T ω x := by
        gcongr
    _ = (ENNReal.ofReal ‖φ x - ψ x‖ + ENNReal.ofReal ‖ψ x - χ x‖) / B.rgLipNorm T ω x := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    _ = ENNReal.ofReal ‖φ x - ψ x‖ / B.rgLipNorm T ω x +
          ENNReal.ofReal ‖ψ x - χ x‖ / B.rgLipNorm T ω x := by
        rw [ENNReal.add_div]
    _ ≤ (⨆ a : B.Alg, ENNReal.ofReal ‖φ a - ψ a‖ / B.rgLipNorm T ω a) +
          (⨆ a : B.Alg, ENNReal.ofReal ‖ψ a - χ a‖ / B.rgLipNorm T ω a) :=
        add_le_add
          (le_iSup (fun a : B.Alg ↦ ENNReal.ofReal ‖φ a - ψ a‖ / B.rgLipNorm T ω a) x)
          (le_iSup (fun a : B.Alg ↦ ENNReal.ofReal ‖ψ a - χ a‖ / B.rgLipNorm T ω a) x)

/-- Inter-scale covariance `φ (x * α x) - φ x * φ (α x)`. -/
def scaleCov (φ : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (x : B.Alg) : ℂ :=
  φ (x * α x) - φ x * φ (α x)

end RGScaleMetric

section RGWitnesses

variable (B : BoundedSystem.{u})

private theorem exists_asymmetric_coarse_machinery :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg)
      (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      ¬ Function.Surjective α ∧
      E 1 = 1 ∧
      posMapEndComp E (starAlgHomPosMap α) = starAlgHomPosMap (StarAlgHom.id ℂ B.Alg) ∧
      pullbackPosMap α ω = ω ∧
      B.rgPullback E ω = ω ∧
      1 < (ω (T 1)).re ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      0 < (ω P).re ∧ (ω P).re < (ω (1 - P)).re ∧ (ω (1 - P)).re < 1 ∧
      E P = (ω P) • (1 : B.Alg) ∧
      (adOp P).comp (starAlgHomCLM α) = 0 ∧
      (posMapCLM ω).comp ((leftMulCLM P).comp (starAlgHomCLM α)) =
        ω P • posMapCLM ω := by
  have conj_nonneg : ∀ (a : B.Alg) {x : B.Alg}, (0 : B.Alg) ≤ x → (0 : B.Alg) ≤ star a * x * a := by
    intro a x hx
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hx
    rcases hx with ⟨y, rfl⟩
    have h : star a * (star y * y) * a = star (y * a) * (y * a) := by
      rw [star_mul]; simp only [mul_assoc]
    rw [h]; exact star_mul_self_nonneg _
  rcases B.cuntz_gen with ⟨s₁, s₂, hs1, hs2, hsum, hgen⟩
  have h12 : star s₁ * s₂ = 0 := by
    have h := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hsum
    rw [mul_one, mul_add, add_mul] at h
    have ha : star s₁ * (s₁ * star s₁) * s₂ = star s₁ * s₂ := by
      rw [← mul_assoc (star s₁) s₁, hs1, one_mul]
    have hb : star s₁ * (s₂ * star s₂) * s₂ = star s₁ * s₂ := by
      rw [mul_assoc (star s₁) (s₂ * star s₂) s₂, mul_assoc s₂ (star s₂) s₂, hs2, mul_one]
    rw [ha, hb] at h; exact add_eq_left.mp h
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12; simpa [star_mul] using h
  let αc : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := fun x ↦ s₁ * x * star s₁ + s₂ * x * star s₂
      map_one' := by simp only [mul_one]; exact hsum
      map_mul' := fun x y ↦ by
        rw [add_mul, mul_add, mul_add]
        have ha : (s₁ * x * star s₁) * (s₁ * y * star s₁) = s₁ * (x * y) * star s₁ := by
          calc (s₁ * x * star s₁) * (s₁ * y * star s₁)
              = s₁ * x * (star s₁ * s₁) * y * star s₁ := by simp only [mul_assoc]
            _ = s₁ * (x * y) * star s₁ := by rw [hs1, mul_one]; simp only [mul_assoc]
        have hb : (s₁ * x * star s₁) * (s₂ * y * star s₂) = 0 := by
          calc (s₁ * x * star s₁) * (s₂ * y * star s₂)
              = s₁ * x * (star s₁ * s₂) * y * star s₂ := by simp only [mul_assoc]
            _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
        have hc : (s₂ * x * star s₂) * (s₁ * y * star s₁) = 0 := by
          calc (s₂ * x * star s₂) * (s₁ * y * star s₁)
              = s₂ * x * (star s₂ * s₁) * y * star s₁ := by simp only [mul_assoc]
            _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
        have hd : (s₂ * x * star s₂) * (s₂ * y * star s₂) = s₂ * (x * y) * star s₂ := by
          calc (s₂ * x * star s₂) * (s₂ * y * star s₂)
              = s₂ * x * (star s₂ * s₂) * y * star s₂ := by simp only [mul_assoc]
            _ = s₂ * (x * y) * star s₂ := by rw [hs2, mul_one]; simp only [mul_assoc]
        rw [ha, hb, hc, hd, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [mul_add, add_mul]; abel
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
          ← smul_add, hsum]
      map_star' := fun x ↦ by simp only [star_add, star_mul, star_star, mul_assoc] }
  have hαc_ns : ¬ Function.Surjective αc := by
    intro hsurj
    rcases hsurj (s₁ * star s₂) with ⟨x, hx⟩
    have hm := congrArg (fun u : B.Alg ↦ star s₁ * u * s₂) hx
    have hl : star s₁ * αc x * s₂ = 0 := by
      change star s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * s₂ = 0
      rw [mul_add, add_mul]
      have ha : star s₁ * (s₁ * x * star s₁) * s₂ = 0 := by
        calc star s₁ * (s₁ * x * star s₁) * s₂
            = (star s₁ * s₁) * x * (star s₁ * s₂) := by simp only [mul_assoc]
          _ = 0 := by rw [h12, mul_zero]
      have hb : star s₁ * (s₂ * x * star s₂) * s₂ = 0 := by
        calc star s₁ * (s₂ * x * star s₂) * s₂
            = (star s₁ * s₂) * x * (star s₂ * s₂) := by simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      rw [ha, hb, add_zero]
    have hr : star s₁ * (s₁ * star s₂) * s₂ = 1 := by
      calc star s₁ * (s₁ * star s₂) * s₂ = (star s₁ * s₁) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [hs1, hs2, mul_one]
    rw [hl, hr] at hm
    exact zero_ne_one hm
  let Ec : B.Alg →ₚ[ℂ] B.Alg :=
    { toLinearMap :=
        { toFun := fun x ↦ ((1 / 4 : ℝ) : ℂ) • (star s₁ * x * s₁) +
            ((3 / 4 : ℝ) : ℂ) • (star s₂ * x * s₂)
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, smul_add]; abel
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add]
            rw [smul_comm c, smul_comm c] }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hd : (((1 / 4 : ℝ) : ℂ) • (star s₁ * y * s₁) +
            ((3 / 4 : ℝ) : ℂ) • (star s₂ * y * s₂)) -
            (((1 / 4 : ℝ) : ℂ) • (star s₁ * x * s₁) +
            ((3 / 4 : ℝ) : ℂ) • (star s₂ * x * s₂)) =
            ((1 / 4 : ℝ) : ℂ) • (star s₁ * (y - x) * s₁) +
              ((3 / 4 : ℝ) : ℂ) • (star s₂ * (y - x) * s₂) := by
          simp only [mul_sub, sub_mul, smul_sub]; abel
        exact sub_nonneg.mp (by
          rw [hd]
          have smul_nn : ∀ {r : ℝ} {z : B.Alg}, 0 ≤ r → (0 : B.Alg) ≤ z →
              (0 : B.Alg) ≤ (r : ℂ) • z := by
            intro r z hr hz
            rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hz
            rcases hz with ⟨w, hw⟩
            have heq : (r : ℂ) • z =
                star (((Real.sqrt r : ℝ) : ℂ) • w) * (((Real.sqrt r : ℝ) : ℂ) • w) := by
              rw [hw, star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
                ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
            rw [heq]; exact star_mul_self_nonneg _
          exact add_nonneg (smul_nn (by norm_num) (conj_nonneg s₁ hsub))
            (smul_nn (by norm_num) (conj_nonneg s₂ hsub))) }
  have hEc1 : Ec 1 = 1 := by
    change ((1 / 4 : ℝ) : ℂ) • (star s₁ * 1 * s₁) + ((3 / 4 : ℝ) : ℂ) • (star s₂ * 1 * s₂) = 1
    rw [mul_one, mul_one, hs1, hs2, ← add_smul]
    norm_num
  have hEc_left : ∀ x : B.Alg, Ec (αc x) = x := fun x ↦ by
    change ((1 / 4 : ℝ) : ℂ) • (star s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * s₁) +
      ((3 / 4 : ℝ) : ℂ) • (star s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * s₂) = x
    have ha : star s₁ * (s₁ * x * star s₁ + s₂ * x * star s₂) * s₁ = x := by
      rw [mul_add, add_mul]
      have hL : star s₁ * (s₁ * x * star s₁) * s₁ = x := by
        calc star s₁ * (s₁ * x * star s₁) * s₁ = (star s₁ * s₁) * x * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = x := by rw [hs1, one_mul, mul_one]
      have hR : star s₁ * (s₂ * x * star s₂) * s₁ = 0 := by
        calc star s₁ * (s₂ * x * star s₂) * s₁ = (star s₁ * s₂) * x * (star s₂ * s₁) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h12, zero_mul, zero_mul]
      rw [hL, hR, add_zero]
    have hb : star s₂ * (s₁ * x * star s₁ + s₂ * x * star s₂) * s₂ = x := by
      rw [mul_add, add_mul]
      have hL : star s₂ * (s₁ * x * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₁ * x * star s₁) * s₂ = (star s₂ * s₁) * x * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      have hR : star s₂ * (s₂ * x * star s₂) * s₂ = x := by
        calc star s₂ * (s₂ * x * star s₂) * s₂ = (star s₂ * s₂) * x * (star s₂ * s₂) := by
              simp only [mul_assoc]
          _ = x := by rw [hs2, one_mul, mul_one]
      rw [hL, hR, zero_add]
    rw [ha, hb, ← add_smul]
    norm_num
  have hEc_norm : ∀ x : B.Alg, ‖Ec x‖ ≤ ‖x‖ := fun x ↦ by
    have hn1 : ‖s₁‖ ≤ 1 := by
      have hsq : ‖s₁‖ * ‖s₁‖ ≤ 1 := by rw [← CStarRing.norm_star_mul_self, hs1, norm_one]
      nlinarith [norm_nonneg s₁]
    have hn2 : ‖s₂‖ ≤ 1 := by
      have hsq : ‖s₂‖ * ‖s₂‖ ≤ 1 := by rw [← CStarRing.norm_star_mul_self, hs2, norm_one]
      nlinarith [norm_nonneg s₂]
    have hterm : ∀ s : B.Alg, ‖s‖ ≤ 1 → ‖star s * x * s‖ ≤ ‖x‖ := fun s hs ↦ by
      calc ‖star s * x * s‖ ≤ ‖star s * x‖ * ‖s‖ := norm_mul_le _ _
        _ ≤ (‖star s‖ * ‖x‖) * ‖s‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg s)
        _ = (‖s‖ * ‖s‖) * ‖x‖ := by rw [norm_star]; ring
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg s]) (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    change ‖((1 / 4 : ℝ) : ℂ) • (star s₁ * x * s₁) + ((3 / 4 : ℝ) : ℂ) • (star s₂ * x * s₂)‖ ≤ ‖x‖
    calc ‖((1 / 4 : ℝ) : ℂ) • (star s₁ * x * s₁) + ((3 / 4 : ℝ) : ℂ) • (star s₂ * x * s₂)‖
        ≤ ‖((1 / 4 : ℝ) : ℂ) • (star s₁ * x * s₁)‖ +
            ‖((3 / 4 : ℝ) : ℂ) • (star s₂ * x * s₂)‖ := norm_add_le _ _
      _ = (1 / 4 : ℝ) * ‖star s₁ * x * s₁‖ + (3 / 4 : ℝ) * ‖star s₂ * x * s₂‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 4 : ℝ) * ‖x‖ + (3 / 4 : ℝ) * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hterm s₁ hn1) (by norm_num))
            (mul_le_mul_of_nonneg_left (hterm s₂ hn2) (by norm_num))
      _ = ‖x‖ := by ring
  let MEc : B.Alg →L[ℂ] B.Alg :=
    Ec.toLinearMap.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact hEc_norm x)
  have hMEc_le : ‖MEc‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; exact hEc_norm x
  obtain ⟨ω, hω1, hω_fix⟩ := B.exists_rg_fixed_state (M := MEc) rfl hEc1 hMEc_le
  have hω_Ec : ∀ x : B.Alg, ω (Ec x) = ω x := fun x ↦ congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ f x) hω_fix
  have hω_αc : ∀ x : B.Alg, ω (αc x) = ω x := fun x ↦ by
    rw [← hω_Ec (αc x), hEc_left]
  let Pc : B.Alg := s₁ * star s₁
  have hPc : IsProjection Pc :=
    ⟨by rw [star_mul, star_star]
        calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
              simp only [mul_assoc]
          _ = s₁ * star s₁ := by rw [hs1, mul_one],
     by change star (s₁ * star s₁) = _; rw [star_mul, star_star]⟩
  have hEc_Pc : Ec Pc = ((1 / 4 : ℝ) : ℂ) • (1 : B.Alg) := by
    change ((1 / 4 : ℝ) : ℂ) • (star s₁ * (s₁ * star s₁) * s₁) +
      ((3 / 4 : ℝ) : ℂ) • (star s₂ * (s₁ * star s₁) * s₂) = _
    have ha : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [hs1, mul_one]
    have hb : star s₂ * (s₁ * star s₁) * s₂ = 0 := by
      calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * (star s₁ * s₂) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, zero_mul]
    rw [ha, hb, smul_zero, add_zero]
  have hωPc : ω Pc = ((1 / 4 : ℝ) : ℂ) := by
    rw [← hω_Ec Pc, hEc_Pc, map_smul, hω1, smul_eq_mul, mul_one]
  have hωQc : ω (1 - Pc) = ((3 / 4 : ℝ) : ℂ) := by
    rw [map_sub, hω1, hωPc]; norm_num
  have hPc0 : Pc ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hωPc; norm_num at hωPc
  have hPc1 : Pc ≠ 1 := fun h1' ↦ by rw [h1', hω1] at hωPc; norm_num at hωPc
  have hPc_comm : ∀ x : B.Alg, Pc * αc x = αc x * Pc := fun x ↦ by
    change (s₁ * star s₁) * (s₁ * x * star s₁ + s₂ * x * star s₂) =
      (s₁ * x * star s₁ + s₂ * x * star s₂) * (s₁ * star s₁)
    rw [mul_add, add_mul]
    have hL1 : (s₁ * star s₁) * (s₁ * x * star s₁) = s₁ * x * star s₁ := by
      calc (s₁ * star s₁) * (s₁ * x * star s₁) = s₁ * (star s₁ * s₁) * x * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * x * star s₁ := by rw [hs1, mul_one]
    have hL2 : (s₁ * star s₁) * (s₂ * x * star s₂) = 0 := by
      calc (s₁ * star s₁) * (s₂ * x * star s₂) = s₁ * (star s₁ * s₂) * x * star s₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
    have hR1 : (s₁ * x * star s₁) * (s₁ * star s₁) = s₁ * x * star s₁ := by
      calc (s₁ * x * star s₁) * (s₁ * star s₁) = s₁ * x * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * x * star s₁ := by rw [hs1, mul_one]
    have hR2 : (s₂ * x * star s₂) * (s₁ * star s₁) = 0 := by
      calc (s₂ * x * star s₂) * (s₁ * star s₁) = s₂ * x * (star s₂ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    rw [hL1, hL2, hR1, hR2]
  have hPc_indep : ∀ x : B.Alg, ω (Pc * αc x) = ω Pc * ω x := fun x ↦ by
    have hEc_mul : Ec (Pc * αc x) = ((1 / 4 : ℝ) : ℂ) • x := by
      change ((1 / 4 : ℝ) : ℂ) •
          (star s₁ * ((s₁ * star s₁) * (s₁ * x * star s₁ + s₂ * x * star s₂)) * s₁) +
        ((3 / 4 : ℝ) : ℂ) •
          (star s₂ * ((s₁ * star s₁) * (s₁ * x * star s₁ + s₂ * x * star s₂)) * s₂) = _
      have hprod : (s₁ * star s₁) * (s₁ * x * star s₁ + s₂ * x * star s₂) = s₁ * x * star s₁ := by
        rw [mul_add]
        have ha : (s₁ * star s₁) * (s₁ * x * star s₁) = s₁ * x * star s₁ := by
          calc (s₁ * star s₁) * (s₁ * x * star s₁) = s₁ * (star s₁ * s₁) * x * star s₁ := by
                simp only [mul_assoc]
            _ = s₁ * x * star s₁ := by rw [hs1, mul_one]
        have hb : (s₁ * star s₁) * (s₂ * x * star s₂) = 0 := by
          calc (s₁ * star s₁) * (s₂ * x * star s₂) = s₁ * (star s₁ * s₂) * x * star s₂ := by
                simp only [mul_assoc]
            _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
        rw [ha, hb, add_zero]
      rw [hprod]
      have ha : star s₁ * (s₁ * x * star s₁) * s₁ = x := by
        calc star s₁ * (s₁ * x * star s₁) * s₁ = (star s₁ * s₁) * x * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = x := by rw [hs1, one_mul, mul_one]
      have hb : star s₂ * (s₁ * x * star s₁) * s₂ = 0 := by
        calc star s₂ * (s₁ * x * star s₁) * s₂ = (star s₂ * s₁) * x * (star s₁ * s₂) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h21, zero_mul, zero_mul]
      rw [ha, hb, smul_zero, add_zero]
    rw [← hω_Ec (Pc * αc x), hEc_mul, map_smul, smul_eq_mul, hωPc]
  have hω_faith : IsFaithful ω := by
    intro x hx
    by_contra hxne
    have hgen' : ∀ S : StarSubalgebra ℂ B.Alg, IsClosed (S : Set B.Alg) →
        s₁ ∈ S → s₂ ∈ S → ∀ y : B.Alg, y ∈ S := by
      intro S hS hs1' hs2' y
      have hadj : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ S :=
        StarAlgebra.adjoin_le (by intro z hz; rcases hz with rfl | rfl <;> assumption)
      have htop := StarSubalgebra.topologicalClosure_minimal hadj hS
      rw [hgen] at htop; exact htop trivial
    rcases cuntz_exists_mul_eq_one_of_ne_zero hs1 hs2 hsum hgen' (show star x * x ≠ 0 from by
      intro h0
      have hsq : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
      exact hxne (norm_eq_zero.mp (mul_self_eq_zero.mp hsq))) with ⟨u, v, huv⟩
    have hL_closed : ∀ y : B.Alg, ω (star y * y) = 0 →
        ∀ a : B.Alg, ω (star (a * y) * (a * y)) = 0 := by
      intro y hy a
      have hnorm_eq : ∀ z : B.Alg,
          ⟪ω.gnsStarAlgHom z (gnsCyclicVector ω), ω.gnsStarAlgHom z (gnsCyclicVector ω)⟫_ℂ =
            ω (star z * z) := fun z ↦ by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, ← mul_apply_eq_comp, ← map_mul]
        exact gns_expectation ω (star z * z)
      have hy0 : ω.gnsStarAlgHom y (gnsCyclicVector ω) = 0 := by
        rw [← norm_eq_zero]
        have hre := congrArg Complex.re (hnorm_eq y)
        rw [inner_self_eq_norm_sq_to_K, hy] at hre
        simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.zero_re] at hre
        exact sq_eq_zero_iff.mp hre
      have hmul0 : ω.gnsStarAlgHom (a * y) (gnsCyclicVector ω) = 0 := by
        rw [map_mul, mul_apply_eq_comp, hy0, map_zero]
      rw [← hnorm_eq (a * y), hmul0, inner_zero_left]
    have hR_gen : ∀ y : B.Alg, ω (star y * y) = 0 →
        ω (star (y * s₁) * (y * s₁)) = 0 ∧ ω (star (y * s₂) * (y * s₂)) = 0 := by
      intro y hy
      have hEc0 : ω (Ec (star y * y)) = 0 := by rw [hω_Ec, hy]
      have h1nn : (0 : ℂ) ≤ ((1 / 4 : ℝ) : ℂ) * ω (star s₁ * (star y * y) * s₁) := by
        exact mul_nonneg (by rw [Complex.nonneg_iff]; exact ⟨by norm_num, rfl⟩)
          (posMap_nonneg ω (conj_nonneg s₁ (star_mul_self_nonneg y)))
      have h2nn : (0 : ℂ) ≤ ((3 / 4 : ℝ) : ℂ) * ω (star s₂ * (star y * y) * s₂) :=
        mul_nonneg (by rw [Complex.nonneg_iff]; exact ⟨by norm_num, rfl⟩)
          (posMap_nonneg ω (conj_nonneg s₂ (star_mul_self_nonneg y)))
      have hsum0 : ((1 / 4 : ℝ) : ℂ) * ω (star s₁ * (star y * y) * s₁) +
          ((3 / 4 : ℝ) : ℂ) * ω (star s₂ * (star y * y) * s₂) = 0 := by
        change ω (((1 / 4 : ℝ) : ℂ) • (star s₁ * (star y * y) * s₁) +
          ((3 / 4 : ℝ) : ℂ) • (star s₂ * (star y * y) * s₂)) = 0 at hEc0
        rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hEc0
      have h1z : ((1 / 4 : ℝ) : ℂ) * ω (star s₁ * (star y * y) * s₁) = 0 :=
        le_antisymm (by rw [← hsum0]; exact le_add_of_nonneg_right h2nn) h1nn
      have h2z : ((3 / 4 : ℝ) : ℂ) * ω (star s₂ * (star y * y) * s₂) = 0 :=
        le_antisymm (by rw [← hsum0]; exact le_add_of_nonneg_left h1nn) h2nn
      have h1' : ω (star s₁ * (star y * y) * s₁) = 0 :=
        (mul_eq_zero.mp h1z).resolve_left (by norm_num)
      have h2' : ω (star s₂ * (star y * y) * s₂) = 0 :=
        (mul_eq_zero.mp h2z).resolve_left (by norm_num)
      exact ⟨by simpa only [star_mul, mul_assoc] using h1',
             by simpa only [star_mul, mul_assoc] using h2'⟩
    have hR_star : ∀ y : B.Alg, ω (star y * y) = 0 →
        ω (star (y * star s₁) * (y * star s₁)) = 0 ∧ ω (star (y * star s₂) *
          (y * star s₂)) = 0 := by
      intro y hy
      have hEc_conj : ∀ t : B.Alg,
          star (y * star t) * (y * star t) = t * (star y * y) * star t := fun t ↦ by
        rw [star_mul, star_star]; simp only [mul_assoc]
      have h1' : ω (star (y * star s₁) * (y * star s₁)) = 0 := by
        rw [hEc_conj s₁, ← hω_Ec]
        have heval : Ec (s₁ * (star y * y) * star s₁) = ((1 / 4 : ℝ) : ℂ) • (star y * y) := by
          change ((1 / 4 : ℝ) : ℂ) • (star s₁ * (s₁ * (star y * y) * star s₁) * s₁) +
            ((3 / 4 : ℝ) : ℂ) • (star s₂ * (s₁ * (star y * y) * star s₁) * s₂) = _
          have ha : star s₁ * (s₁ * (star y * y) * star s₁) * s₁ = star y * y := by
            calc star s₁ * (s₁ * (star y * y) * star s₁) * s₁
                = (star s₁ * s₁) * (star y * y) * (star s₁ * s₁) := by simp only [mul_assoc]
              _ = star y * y := by rw [hs1, one_mul, mul_one]
          have hb : star s₂ * (s₁ * (star y * y) * star s₁) * s₂ = 0 := by
            calc star s₂ * (s₁ * (star y * y) * star s₁) * s₂
                = (star s₂ * s₁) * (star y * y) * (star s₁ * s₂) := by simp only [mul_assoc]
              _ = 0 := by rw [h21, zero_mul, zero_mul]
          rw [ha, hb, smul_zero, add_zero]
        rw [heval, map_smul, hy, smul_zero]
      have h2' : ω (star (y * star s₂) * (y * star s₂)) = 0 := by
        rw [hEc_conj s₂, ← hω_Ec]
        have heval : Ec (s₂ * (star y * y) * star s₂) = ((3 / 4 : ℝ) : ℂ) • (star y * y) := by
          change ((1 / 4 : ℝ) : ℂ) • (star s₁ * (s₂ * (star y * y) * star s₂) * s₁) +
            ((3 / 4 : ℝ) : ℂ) • (star s₂ * (s₂ * (star y * y) * star s₂) * s₂) = _
          have ha : star s₁ * (s₂ * (star y * y) * star s₂) * s₁ = 0 := by
            calc star s₁ * (s₂ * (star y * y) * star s₂) * s₁
                = (star s₁ * s₂) * (star y * y) * (star s₂ * s₁) := by simp only [mul_assoc]
              _ = 0 := by rw [h12, zero_mul, zero_mul]
          have hb : star s₂ * (s₂ * (star y * y) * star s₂) * s₂ = star y * y := by
            calc star s₂ * (s₂ * (star y * y) * star s₂) * s₂
                = (star s₂ * s₂) * (star y * y) * (star s₂ * s₂) := by simp only [mul_assoc]
              _ = star y * y := by rw [hs2, one_mul, mul_one]
          rw [ha, hb, smul_zero, zero_add]
        rw [heval, map_smul, hy, smul_zero]
      exact ⟨h1', h2'⟩
    let R : StarSubalgebra ℂ B.Alg :=
      { carrier := { b : B.Alg | ∀ y : B.Alg, ω (star y * y) = 0 →
          ω (star (y * b) * (y * b)) = 0 ∧ ω (star (y * star b) * (y * star b)) = 0 }
        mul_mem' := fun {a b} ha hb y hy ↦ by
          refine ⟨?_, ?_⟩
          · have h := (hb (y * a) (ha y hy).1).1
            simpa only [mul_assoc] using h
          · have h := (ha (y * star b) (hb y hy).2).2
            simpa only [star_mul, mul_assoc] using h
        one_mem' := fun y hy ↦ ⟨by simpa using hy, by simpa using hy⟩
        add_mem' := fun {a b} ha hb y hy ↦ by
          have hadd : ∀ p q : B.Alg, ω (star p * p) = 0 → ω (star q * q) = 0 →
              ω (star (p + q) * (p + q)) = 0 := fun p q hp hq ↦ by
            have hle : star (p + q) * (p + q) ≤
                ((2 : ℝ) : ℂ) • (star p * p + star q * q) := by
              have hdiff : ((2 : ℝ) : ℂ) • (star p * p + star q * q) -
                  star (p + q) * (p + q) = star (p - q) * (p - q) := by
                rw [star_add, star_sub, Complex.ofReal_ofNat, two_smul]
                noncomm_ring
              exact sub_nonneg.mp (by rw [hdiff]; exact star_mul_self_nonneg _)
            have h0 := posMap_nonneg ω (star_mul_self_nonneg (p + q))
            have hle' : ω (star (p + q) * (p + q)) ≤ 0 := by
              calc ω (star (p + q) * (p + q))
                  ≤ ω (((2 : ℝ) : ℂ) • (star p * p + star q * q)) := ω.monotone hle
                _ = 0 := by rw [map_smul, map_add, hp, hq, add_zero, smul_zero]
            exact le_antisymm hle' h0
          exact ⟨by rw [mul_add]; exact hadd _ _ (ha y hy).1 (hb y hy).1,
                 by rw [star_add, mul_add]; exact hadd _ _ (ha y hy).2 (hb y hy).2⟩
        zero_mem' := fun _ _ ↦ by simp
        algebraMap_mem' := fun c y hy ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          refine ⟨?_, ?_⟩
          · rw [mul_smul_comm, mul_one, star_smul, smul_mul_smul_comm, map_smul, hy, smul_zero]
          · rw [star_smul, star_one, mul_smul_comm, mul_one, star_smul, smul_mul_smul_comm,
              map_smul, hy, smul_zero]
        star_mem' := fun {a} ha y hy ↦ ⟨(ha y hy).2, by rw [star_star]; exact (ha y hy).1⟩ }
    have hR_closed : IsClosed (R : Set B.Alg) := by
      have heq : (R : Set B.Alg) = ⋂ y ∈ { y : B.Alg | ω (star y * y) = 0 },
          ({ b : B.Alg | ω (star (y * b) * (y * b)) = 0 } ∩
           { b : B.Alg | ω (star (y * star b) * (y * star b)) = 0 }) := by
        ext b; simp [R]
      rw [heq]
      refine isClosed_biInter fun y _ ↦ IsClosed.inter ?_ ?_
      · exact isClosed_eq ((posMap_continuous ω).comp
          ((continuous_star.comp (continuous_const.mul continuous_id)).mul
            (continuous_const.mul continuous_id))) continuous_const
      · exact isClosed_eq ((posMap_continuous ω).comp
          ((continuous_star.comp (continuous_const.mul continuous_star)).mul
            (continuous_const.mul continuous_star))) continuous_const
    have hadj : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ R := by
      rw [StarAlgebra.adjoin_le_iff]
      rintro b (rfl | rfl)
      · exact fun y hy ↦ ⟨(hR_gen y hy).1, (hR_star y hy).1⟩
      · exact fun y hy ↦ ⟨(hR_gen y hy).2, (hR_star y hy).2⟩
    have htop := StarSubalgebra.topologicalClosure_minimal hadj hR_closed
    rw [hgen] at htop
    have hv : v ∈ R := htop trivial
    have h1_zero : ω (star (u * (star x * x) * v) * (u * (star x * x) * v)) = 0 := by
      have hux : ω (star (u * (star x * x)) * (u * (star x * x))) = 0 := by
        have h := hL_closed x hx (u * star x)
        simpa only [mul_assoc] using h
      exact (hv (u * (star x * x)) hux).1
    rw [huv, star_one, mul_one, hω1] at h1_zero
    exact one_ne_zero h1_zero
  let Tc : B.Alg →L[ℂ] B.Alg :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ star s₁ * x * s₁ + star s₂ * x * s₂
        map_add' := fun x y ↦ by simp only [mul_add, add_mul]; abel
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add] }
      (‖star s₁‖ * ‖s₁‖ + ‖star s₂‖ * ‖s₂‖)
      fun x ↦ by
        have h1' : ‖star s₁ * x * s₁‖ ≤ ‖star s₁‖ * ‖s₁‖ * ‖x‖ := by
          calc ‖star s₁ * x * s₁‖ ≤ ‖star s₁ * x‖ * ‖s₁‖ := norm_mul_le _ _
            _ ≤ (‖star s₁‖ * ‖x‖) * ‖s₁‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ = ‖star s₁‖ * ‖s₁‖ * ‖x‖ := by ring
        have h2' : ‖star s₂ * x * s₂‖ ≤ ‖star s₂‖ * ‖s₂‖ * ‖x‖ := by
          calc ‖star s₂ * x * s₂‖ ≤ ‖star s₂ * x‖ * ‖s₂‖ := norm_mul_le _ _
            _ ≤ (‖star s₂‖ * ‖x‖) * ‖s₂‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ = ‖star s₂‖ * ‖s₂‖ * ‖x‖ := by ring
        calc ‖star s₁ * x * s₁ + star s₂ * x * s₂‖
            ≤ ‖star s₁ * x * s₁‖ + ‖star s₂ * x * s₂‖ := norm_add_le _ _
          _ ≤ ‖star s₁‖ * ‖s₁‖ * ‖x‖ + ‖star s₂‖ * ‖s₂‖ * ‖x‖ := add_le_add h1' h2'
          _ = (‖star s₁‖ * ‖s₁‖ + ‖star s₂‖ * ‖s₂‖) * ‖x‖ := by ring
  have hTc1 : Tc 1 = (2 : ℂ) • (1 : B.Alg) := by
    change star s₁ * 1 * s₁ + star s₂ * 1 * s₂ = (2 : ℂ) • (1 : B.Alg)
    rw [mul_one, mul_one, hs1, hs2, two_smul]
  have hTc_ω : 1 < (ω (Tc 1)).re := by
    rw [hTc1, map_smul, hω1, smul_eq_mul, mul_one]; norm_num
  refine ⟨ω, αc, Ec, Tc, Pc, hω1, hω_faith, hαc_ns, hEc1,
    by ext x; exact hEc_left x, by ext x; exact hω_αc x, hω_fix,
    hTc_ω, hPc, hPc0, hPc1, ?_, ?_, ?_, ?_,
    by ext x; change Pc * αc x - αc x * Pc = 0; rw [hPc_comm x, sub_self],
    by ext x; change ω (Pc * αc x) = ω Pc * ω x; exact hPc_indep x⟩
  · rw [hωPc]; norm_num
  · rw [hωPc, hωQc]; norm_num
  · rw [hωQc]; norm_num
  · rw [hEc_Pc, hωPc]

/-- `B` admits a faithful asymmetric RG fixed state `ω`, a non-surjective scale endomorphism `α`, a
unital positive coarse-graining left inverse `E`, a transfer operator `T`, an asymmetric projection
`P`, and a non-fixed state `ψ` flowing under `rgPullback E`. -/
theorem exists_asymmetric_rg_flow_witness :
    ∃ (ω ψ : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg)
      (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ ψ 1 = 1 ∧
      ¬ Function.Surjective α ∧
      E 1 = 1 ∧ posMapEndComp E (starAlgHomPosMap α) = starAlgHomPosMap (StarAlgHom.id ℂ B.Alg) ∧
      pullbackPosMap α ω = ω ∧
      B.rgPullback E ω = ω ∧
      1 < (ω (T 1)).re ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      0 < (ω P).re ∧ (ω P).re < (ω (1 - P)).re ∧ (ω (1 - P)).re < 1 ∧
      ψ P ≠ ω P ∧ B.rgPullback E ψ ≠ ψ := by
  have conj_nonneg : ∀ (a : B.Alg) {x : B.Alg}, (0 : B.Alg) ≤ x → (0 : B.Alg) ≤ star a * x * a := by
    intro a x hx
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hx
    rcases hx with ⟨y, rfl⟩
    have h : star a * (star y * y) * a = star (y * a) * (y * a) := by
      rw [star_mul]; simp only [mul_assoc]
    rw [h]; exact star_mul_self_nonneg _
  rcases B.exists_asymmetric_coarse_machinery with
    ⟨ω, α, E, T, P, hω1, hfaith, hα_ns, hE1, hE_left, hω_α, hω_fix,
      hT_ω, hP, hP0, hP1, hωP_pos, hωP_lt, hωQ_lt, hEP, _, _⟩
  have hωP_ne : ω P ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
  have hωP_re : ω P = ((ω P).re : ℂ) := proj_state_re ω hP
  let ψ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ (ω P)⁻¹ * ω (P * x * P)
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, map_add]
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hnn := posMap_nonneg ω (by simpa only [hP.2.star_eq] using conj_nonneg P hsub)
        have hinv : (0 : ℂ) ≤ (ω P)⁻¹ := by
          rw [hωP_re, ← Complex.ofReal_inv, Complex.nonneg_iff]
          exact ⟨inv_nonneg.mpr hωP_pos.le, rfl⟩
        have hd : (ω P)⁻¹ * ω (P * y * P) - (ω P)⁻¹ * ω (P * x * P) =
            (ω P)⁻¹ * ω (P * (y - x) * P) := by
          simp only [mul_sub, sub_mul, map_sub]
        exact sub_nonneg.mp (by rw [hd]; exact mul_nonneg hinv hnn) }
  have hψ1 : ψ 1 = 1 := by
    change (ω P)⁻¹ * ω (P * 1 * P) = 1
    have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
    rw [mul_one, hPsq, inv_mul_cancel₀ hωP_ne]
  have hψP : ψ P = 1 := by
    change (ω P)⁻¹ * ω (P * P * P) = 1
    have hPsq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
    rw [hPsq, hPsq, inv_mul_cancel₀ hωP_ne]
  have hψP_ne : ψ P ≠ ω P := by
    rw [hψP]
    intro h1'
    have hre := congrArg Complex.re h1'
    simp only [Complex.one_re] at hre
    linarith [show (ω P).re + (ω (1 - P)).re = 1 by
      have h := congrArg Complex.re (by rw [← map_add, add_sub_cancel, hω1] : ω P + ω (1 - P) = 1)
      simpa using h]
  have hrg_ne : B.rgPullback E ψ ≠ ψ := by
    intro hfix
    have h := congrArg (fun f : B.Alg →ₚ[ℂ] ℂ ↦ f P) hfix
    rw [rgPullback_apply, hEP, map_smul, hψ1, smul_eq_mul, mul_one] at h
    exact hψP_ne h.symm
  exact ⟨ω, ψ, α, E, T, P, hω1, hfaith, hψ1, hα_ns, hE1, hE_left, hω_α, hω_fix,
    hT_ω, hP, hP0, hP1, hωP_pos, hωP_lt, hωQ_lt, hψP_ne, hrg_ne⟩

/-- `B` admits a faithful asymmetric RG fixed state `ω`, an RG operator `T`, and a non-fixed state
`ψ` at positive finite RG scale distance `0 < rgScaleDist T ω ψ ω < ⊤`. -/
theorem exists_anisotropic_rg_scale_metric_witness :
    ∃ (ω ψ : B.Alg →ₚ[ℂ] ℂ) (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ ψ 1 = 1 ∧
      IsProjection P ∧ 0 < (ω P).re ∧ (ω P).re < (ω (1 - P)).re ∧
      0 < B.rgScaleDist T ω ψ ω ∧
      B.rgScaleDist T ω ψ ω < ⊤ := by
  rcases B.exists_faithful_scale_covariant_matrix_factor with
    ⟨ω, _, α, _, _, e, hω1, hfaith, _, _, _, _, _, _, _, _, hα_inv, _, hα_cent, _,
      hA, _, hsumA, _, _, _, _, hA_cent, _, _, hωAeq, hωA_pos, _, _,
      hAα_ad, _, _, hωAα_clm, _⟩
  set A := e * star e
  have hA_sq : A * A = A := by simpa only [hA.2.star_eq] using hA.1
  have hωA : ω A = (2 : ℂ)⁻¹ := by
    have hs : ω A + ω (star e * e) = 1 := by rw [← map_add, hsumA, hω1]
    rw [← hωAeq] at hs
    have h2 : (2 : ℂ) * ω A = 1 := by rw [two_mul]; exact hs
    have h := congrArg ((2 : ℂ)⁻¹ * ·) h2
    rwa [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, mul_one] at h
  have hAα : A * α A = α A * A := sub_eq_zero.mp (congrArg (fun f : B.Alg →L[ℂ] B.Alg ↦ f A) hAα_ad)
  have hαA : IsProjection (α A) :=
    ⟨by rw [← map_star, ← map_mul, hA.1], by change star (α A) = α A; rw [← map_star, hA.2.star_eq]⟩
  have hαA_sq : α A * α A = α A := by simpa only [hαA.2.star_eq] using hαA.1
  let P : B.Alg := A * α A
  have hP_sa : IsSelfAdjoint P := by
    change star (A * α A) = A * α A
    rw [star_mul, hαA.2.star_eq, hA.2.star_eq, hAα]
  have hP : IsProjection P := by
    refine ⟨?_, hP_sa⟩
    rw [hP_sa.star_eq]
    calc (A * α A) * (A * α A) = A * (α A * A) * α A := by simp only [mul_assoc]
      _ = (A * A) * (α A * α A) := by rw [← hAα]; simp only [mul_assoc]
      _ = A * α A := by rw [hA_sq, hαA_sq]
  have hP_sq : P * P = P := by simpa only [hP.2.star_eq] using hP.1
  have hP_cent : P ∈ stateCentralizer ω :=
    (stateCentralizer ω).mul_mem hA_cent (hα_cent ⟨A, hA_cent, rfl⟩)
  have hωP : ω P = (4 : ℂ)⁻¹ := by
    have h := congrArg (fun f : StrongDual ℂ B.Alg ↦ f A) hωAα_clm
    change ω P = ω A * ω A at h
    rw [h, hωA]; norm_num
  have hωP_pos : 0 < (ω P).re := by rw [hωP]; norm_num
  have hωP_lt : (ω P).re < (ω (1 - P)).re := by
    rw [map_sub, hω1, hωP]; norm_num
  have hP_nn : (0 : B.Alg) ≤ P := by rw [← hP.1]; exact star_mul_self_nonneg P
  let ψ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap := (4 : ℂ) • (densityState ω hP_cent hP_nn).toLinearMap
      monotone' := fun x y hxy ↦ by
        have h4 : (0 : ℂ) ≤ (4 : ℂ) := by
          rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.le_def]; exact ⟨by norm_num, rfl⟩
        change (4 : ℂ) * ω (P * x) ≤ (4 : ℂ) * ω (P * y)
        exact sub_nonneg.mp (by
          rw [← mul_sub]
          exact mul_nonneg h4 (sub_nonneg.mpr ((densityState ω hP_cent hP_nn).monotone hxy))) }
  have hψ1 : ψ 1 = 1 := by
    change (4 : ℂ) * ω (P * 1) = 1
    rw [mul_one, hωP]; norm_num
  let T : B.Alg →L[ℂ] B.Alg := ContinuousLinearMap.id ℂ B.Alg
  have hlip : ∀ x : B.Alg,
      B.rgLipNorm T ω x =
        ENNReal.ofReal (Real.sqrt (ω (star (x - ω x • 1) * (x - ω x • 1))).re) := by
    intro x
    refine le_antisymm ?_ (B.norm_centered_le_rgLipNorm T ω x)
    refine iSup₂_le fun y hy ↦ ?_
    have hmem : y ∈ ({x - ω x • (1 : B.Alg)} : Set B.Alg) :=
      hy {x - ω x • (1 : B.Alg)} (Set.mem_singleton _) (fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; exact Set.mem_singleton _)
    rw [Set.mem_singleton_iff.mp hmem]
  have hψP_ne : ψ P ≠ ω P := by
    have hψP : ψ P = 1 := by
      change (4 : ℂ) * ω (P * P) = 1
      rw [hP_sq, hωP]; norm_num
    rw [hψP, hωP]; norm_num
  have hpos : 0 < B.rgScaleDist T ω ψ ω := by
    have hnum : 0 < ‖ψ P - ω P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hψP_ne)
    have hq : 0 < ENNReal.ofReal ‖ψ P - ω P‖ / B.rgLipNorm T ω P := by
      rw [hlip P]
      exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr hnum).ne' ENNReal.ofReal_ne_top
    exact lt_of_lt_of_le hq (le_iSup
      (fun a : B.Alg ↦ ENNReal.ofReal ‖ψ a - ω a‖ / B.rgLipNorm T ω a) P)
  have hfin : B.rgScaleDist T ω ψ ω < ⊤ := by
    have hle : B.rgScaleDist T ω ψ ω ≤ ENNReal.ofReal 2 := by
      refine iSup_le fun x ↦ ?_
      rw [hlip x]
      set y := x - ω x • (1 : B.Alg)
      have hdiff : ψ x - ω x = (4 : ℂ) * ω (P * y) := by
        have h1 : ψ y = ψ x - ω x := by
          simp only [y, map_sub, map_smul, hψ1, smul_eq_mul, mul_one]
        exact h1.symm
      have hinner : ω (P * y) =
          ⟪ω.gnsStarAlgHom P (gnsCyclicVector ω), ω.gnsStarAlgHom y (gnsCyclicVector ω)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, hP.2.star_eq]
        change ω (P * y) =
          ⟪gnsCyclicVector ω, (ω.gnsStarAlgHom P * ω.gnsStarAlgHom y) (gnsCyclicVector ω)⟫_ℂ
        rw [← map_mul, gns_expectation]
      have hPnorm : ‖ω.gnsStarAlgHom P (gnsCyclicVector ω)‖ = 1 / 2 := by
        have hsq : ‖ω.gnsStarAlgHom P (gnsCyclicVector ω)‖ ^ 2 = (ω (star P * P)).re := by
          have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ω.gnsStarAlgHom P (gnsCyclicVector ω))
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star] at h1
          have h2 : ⟪gnsCyclicVector ω,
              (ω.gnsStarAlgHom (star P) * ω.gnsStarAlgHom P) (gnsCyclicVector ω)⟫_ℂ =
              ω (star P * P) := by rw [← map_mul, gns_expectation]
          rw [← mul_apply_eq_comp, h2] at h1
          simpa [← Complex.ofReal_pow] using congrArg Complex.re h1.symm
        rw [hP.1, hωP] at hsq
        have hsq' : ‖ω.gnsStarAlgHom P (gnsCyclicVector ω)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [hsq]; norm_num
        nlinarith [norm_nonneg (ω.gnsStarAlgHom P (gnsCyclicVector ω))]
      have hynorm : ‖ω.gnsStarAlgHom y (gnsCyclicVector ω)‖ = Real.sqrt (ω (star y * y)).re := by
        have hsq : ‖ω.gnsStarAlgHom y (gnsCyclicVector ω)‖ ^ 2 = (ω (star y * y)).re := by
          have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ω.gnsStarAlgHom y (gnsCyclicVector ω))
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star] at h1
          have h2 : ⟪gnsCyclicVector ω,
              (ω.gnsStarAlgHom (star y) * ω.gnsStarAlgHom y) (gnsCyclicVector ω)⟫_ℂ =
              ω (star y * y) := by rw [← map_mul, gns_expectation]
          rw [← mul_apply_eq_comp, h2] at h1
          simpa [← Complex.ofReal_pow] using congrArg Complex.re h1.symm
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hbd : ‖ψ x - ω x‖ ≤ 2 * Real.sqrt (ω (star y * y)).re := by
        rw [hdiff, norm_mul, hinner]
        have h4n : ‖(4 : ℂ)‖ = 4 := by norm_num
        rw [h4n]
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (ω.gnsStarAlgHom P (gnsCyclicVector ω))
          (ω.gnsStarAlgHom y (gnsCyclicVector ω))
        rw [hPnorm, hynorm] at hcs
        linarith
      by_cases h0 : Real.sqrt (ω (star y * y)).re = 0
      · have hzero : ‖ψ x - ω x‖ = 0 := le_antisymm (by linarith [hbd, h0]) (norm_nonneg _)
        simp [hzero]
      · have hpos' : 0 < Real.sqrt (ω (star y * y)).re :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpos').ne' ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.ofReal_le_ofReal hbd
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  exact ⟨ω, ψ, T, P, hω1, hfaith, hψ1, hP, hωP_pos, hωP_lt, hpos, hfin⟩

/-- `B` admits a faithful normalized state `ω` and a nontrivial `ω`-preserving `*-automorphism`
`σ : B.Alg ≃⋆ₐ[ℂ] B.Alg` (`σ ≠ StarAlgEquiv.refl`). -/
theorem exists_modular_aut_witness :
    ∃ (ω : B.Alg →ₚ[ℂ] ℂ) (σ : B.Alg ≃⋆ₐ[ℂ] B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧
      pullbackPosMap σ.toStarAlgHom ω = ω ∧
      σ ≠ StarAlgEquiv.refl ℂ B.Alg := by
  rcases B.exists_symmetric_splitting_witness with
    ⟨ω, _, e, flipAut, _, hω1, hfaith, _, _, _, _, _, _, hω_flip, _,
      hP, hQ, hsum, hswapP, _, _, _, _, _, _, _, hωP_ne, _⟩
  have hPsq_e : (e * star e) * (e * star e) = e * star e := by simpa only [hP.2.star_eq] using hP.1
  have hQsq_e : (star e * e) * (star e * e) = star e * e := by simpa only [hQ.2.star_eq] using hQ.1
  have hQeq_e : star e * e = 1 - e * star e := eq_sub_of_add_eq' hsum
  have hQP_e : (star e * e) * (e * star e) = 0 := by rw [hQeq_e, sub_mul, one_mul, hPsq_e, sub_self]
  have he_pi : (e * star e) * e = e := by
    have h0 : ((1 - e * star e) * e) * star ((1 - e * star e) * e) = 0 := by
      rw [star_mul, star_sub, star_one, hP.2.star_eq]
      calc (1 - e * star e) * e * (star e * (1 - e * star e))
          = (1 - e * star e) * (e * star e) * (1 - e * star e) := by simp only [mul_assoc]
        _ = 0 := by rw [← hQeq_e, hQP_e, zero_mul]
    have hn : ‖star ((1 - e * star e) * e)‖ * ‖star ((1 - e * star e) * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_star, h0, norm_zero]
    rw [norm_star] at hn
    have h1 : (1 - e * star e) * e = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1.symm
  have he_Q : e * (star e * e) = e := by
    have h0 : star (e * (1 - star e * e)) * (e * (1 - star e * e)) = 0 := by
      rw [star_mul, star_sub, star_one, hQ.2.star_eq]
      calc (1 - star e * e) * star e * (e * (1 - star e * e))
          = (1 - star e * e) * (star e * e) * (1 - star e * e) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hQsq_e, sub_self, zero_mul]
    have hn : ‖e * (1 - star e * e)‖ * ‖e * (1 - star e * e)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    have h1 : e * (1 - star e * e) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have he_sq : e * e = 0 := by
    calc e * e = (e * (star e * e)) * ((e * star e) * e) := by rw [he_Q, he_pi]
      _ = e * ((star e * e) * (e * star e)) * e := by simp only [mul_assoc]
      _ = 0 := by rw [hQP_e, mul_zero, zero_mul]
  set P := e * star e
  set Q := star e * e
  have hPQ : P * Q = 0 := by
    calc (e * star e) * (star e * e) = e * (star (e * e)) * e := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 0 := by rw [he_sq, star_zero, mul_zero, zero_mul]
  refine ⟨ω, flipAut, hω1, hfaith, hω_flip, ?_⟩
  intro hrefl
  have hPQ_eq : P = Q := by
    calc P = StarAlgEquiv.refl ℂ B.Alg P := rfl
      _ = flipAut P := by rw [hrefl]
      _ = Q := hswapP
  have hP0 : P = 0 := by
    calc P = P * P := (by simpa only [hP.2.star_eq] using hP.1 : P * P = P).symm
      _ = P * Q := by nth_rw 2 [hPQ_eq]
      _ = 0 := hPQ
  exact hωP_ne (by rw [hP0, map_zero])

/-- `B` admits states `ω`, `ψ`, a non-surjective scale endomorphism `α`, and a projection `P` such
that `scaleCov ω α P = 0` while `scaleCov ψ α P ≠ 0`. -/
theorem exists_interscale_correlated_rg_witness :
    ∃ (ω ψ : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ ψ 1 = 1 ∧
      ¬ Function.Surjective α ∧
      IsProjection P ∧
      B.scaleCov ω α P = 0 ∧
      B.scaleCov ψ α P ≠ 0 := by
  have conj_nonneg : ∀ (a : B.Alg) {x : B.Alg}, (0 : B.Alg) ≤ x → (0 : B.Alg) ≤ star a * x * a := by
    intro a x hx
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hx
    rcases hx with ⟨y, rfl⟩
    have h : star a * (star y * y) * a = star (y * a) * (y * a) := by
      rw [star_mul]; simp only [mul_assoc]
    rw [h]; exact star_mul_self_nonneg _
  rcases B.exists_asymmetric_coarse_machinery with
    ⟨ω, α, _, _, P, hω1, hfaith, hα_ns, _, _, hω_α_eq, _, _, hP, _, _,
      hωP_pos, hωP_lt, _, _, hP_comm_ad, hP_indep_clm⟩
  have hω_α : ∀ x : B.Alg, ω (α x) = ω x := fun x ↦
    congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hω_α_eq
  have hP_comm : ∀ x : B.Alg, P * α x = α x * P := fun x ↦
    sub_eq_zero.mp (congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T x) hP_comm_ad)
  have hP_indep : ∀ x : B.Alg, ω (P * α x) = ω P * ω x := fun x ↦
    congrArg (fun f : StrongDual ℂ B.Alg ↦ f x) hP_indep_clm
  have hcov_ω : B.scaleCov ω α P = 0 := by
    unfold scaleCov
    rw [hP_indep, hω_α, sub_self]
  let R : B.Alg := P * α P + (1 - P) * α (1 - P)
  have hαP : IsProjection (α P) :=
    ⟨by rw [← map_star, ← map_mul, hP.1], by change star (α P) = α P; rw [← map_star, hP.2.star_eq]⟩
  have hPc := hP.complement
  have hαPc : IsProjection (α (1 - P)) := by
    have heq : α (1 - P) = 1 - α P := by rw [map_sub, map_one]
    rw [heq]; exact hαP.complement
  have hcommP : Commute P (α P) := hP_comm P
  have hcommPc : Commute (1 - P) (α (1 - P)) := by
    change (1 - P) * α (1 - P) = α (1 - P) * (1 - P)
    rw [sub_mul, one_mul, mul_sub, mul_one, hP_comm (1 - P)]
  have mk_mul_proj : ∀ {A C : B.Alg}, IsProjection A → IsProjection C → Commute A C →
      IsProjection (A * C) := by
    intro A C hA hC hAC
    have hAsq : A * A = A := by simpa only [hA.2.star_eq] using hA.1
    have hCsq : C * C = C := by simpa only [hC.2.star_eq] using hC.1
    refine ⟨?_, ?_⟩
    · rw [star_mul, hA.2.star_eq, hC.2.star_eq]
      calc C * A * (A * C) = C * (A * A) * C := by simp only [mul_assoc]
        _ = C * A * C := by rw [hAsq]
        _ = A * C * C := by rw [hAC.eq]
        _ = A * (C * C) := by simp only [mul_assoc]
        _ = A * C := by rw [hCsq]
    · change star (A * C) = A * C
      rw [star_mul, hA.2.star_eq, hC.2.star_eq, hAC.eq]
  have hR1 : IsProjection (P * α P) := mk_mul_proj hP hαP hcommP
  have hR2 : IsProjection ((1 - P) * α (1 - P)) := mk_mul_proj hPc hαPc hcommPc
  have hR12 : (P * α P) * ((1 - P) * α (1 - P)) = 0 := by
    have hswap : α P * (1 - P) = (1 - P) * α P := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hP_comm P]
    calc (P * α P) * ((1 - P) * α (1 - P))
        = P * (α P * (1 - P)) * α (1 - P) := by simp only [mul_assoc]
      _ = P * ((1 - P) * α P) * α (1 - P) := by rw [hswap]
      _ = (P * (1 - P)) * (α P * α (1 - P)) := by simp only [mul_assoc]
      _ = 0 := by
        have h0 : P * (1 - P) = 0 := by simpa only [hP.2.star_eq] using hP.mul_complement
        rw [h0, zero_mul]
  have hR21 : ((1 - P) * α (1 - P)) * (P * α P) = 0 := by
    have h := congrArg star hR12
    rw [star_mul, hR1.2.star_eq, hR2.2.star_eq, star_zero] at h
    exact h
  have hR : IsProjection R := by
    refine ⟨?_, ?_⟩
    · change star (P * α P + (1 - P) * α (1 - P)) * (P * α P + (1 - P) * α (1 - P)) = _
      have h1 : (P * α P) * (P * α P) = P * α P := by simpa only [hR1.2.star_eq] using hR1.1
      have h2 : ((1 - P) * α (1 - P)) * ((1 - P) * α (1 - P)) = (1 - P) * α (1 - P) :=
        by simpa only [hR2.2.star_eq] using hR2.1
      rw [star_add, hR1.2.star_eq, hR2.2.star_eq, add_mul, mul_add, mul_add,
        h1, h2, hR12, hR21, add_zero, zero_add]
    · change star (P * α P + (1 - P) * α (1 - P)) = _
      rw [star_add, hR1.2.star_eq, hR2.2.star_eq]
  have hωR : ω R = ω P * ω P + ω (1 - P) * ω (1 - P) := by
    change ω (P * α P + (1 - P) * α (1 - P)) = _
    rw [map_add, hP_indep P]
    have hQ_indep : ω ((1 - P) * α (1 - P)) = ω (1 - P) * ω (1 - P) := by
      rw [sub_mul, one_mul, map_sub, hω_α, hP_indep (1 - P)]
      have h1' : ω (1 - P) = 1 - ω P := by rw [map_sub, hω1]
      rw [h1']; ring
    rw [hQ_indep]
  have hωR_pos : 0 < (ω R).re := by
    have hP_re : ω P = ((ω P).re : ℂ) := proj_state_re ω hP
    have hQ_re : ω (1 - P) = ((ω (1 - P)).re : ℂ) := proj_state_re ω hPc
    rw [hωR, hP_re, hQ_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re]
    nlinarith
  have hωR_ne : ω R ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hωR_pos; exact lt_irrefl 0 hωR_pos
  have hωR_re : ω R = ((ω R).re : ℂ) := proj_state_re ω hR
  let ψ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ (ω R)⁻¹ * ω (R * x * R)
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, map_add]
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hnn := posMap_nonneg ω (by simpa only [hR.2.star_eq] using conj_nonneg R hsub)
        have hinv : (0 : ℂ) ≤ (ω R)⁻¹ := by
          rw [hωR_re, ← Complex.ofReal_inv, Complex.nonneg_iff]
          exact ⟨inv_nonneg.mpr hωR_pos.le, rfl⟩
        have hd : (ω R)⁻¹ * ω (R * y * R) - (ω R)⁻¹ * ω (R * x * R) =
            (ω R)⁻¹ * ω (R * (y - x) * R) := by
          simp only [mul_sub, sub_mul, map_sub]
        exact sub_nonneg.mp (by rw [hd]; exact mul_nonneg hinv hnn) }
  have hψ1 : ψ 1 = 1 := by
    change (ω R)⁻¹ * ω (R * 1 * R) = 1
    have hRsq : R * R = R := by simpa only [hR.2.star_eq] using hR.1
    rw [mul_one, hRsq, inv_mul_cancel₀ hωR_ne]
  have hRP : R * P * R = P * α P := by
    have h2' : (1 - P) * P = 0 := (by simpa only [hPc.2.star_eq] using hP.complement_mul :
      (1 - P) * P = 0)
    have hPP : P * P = P := (by simpa only [hP.2.star_eq] using hP.1)
    have hαP_c : α P * P = P * α P := (hP_comm P).symm
    have hαPc_c : α (1 - P) * P = P * α (1 - P) := (hP_comm (1 - P)).symm
    calc R * P * R = (P * α P * P + (1 - P) * α (1 - P) * P) * R := by
          simp only [R, add_mul]
      _ = (P * α P) * R := by
          have ha : P * α P * P = P * α P := by
            rw [mul_assoc, hαP_c, ← mul_assoc, hPP]
          have hb : (1 - P) * α (1 - P) * P = 0 := by
            rw [mul_assoc, hαPc_c, ← mul_assoc, h2', zero_mul]
          rw [ha, hb, add_zero]
      _ = P * α P := by
          simp only [R, mul_add, hR12, add_zero, (by simpa only [hR1.2.star_eq] using hR1.1)]
  have hRαP : R * α P * R = P * α P := by
    have hαPP : α P * α P = α P := (by simpa only [hαP.2.star_eq] using hαP.1)
    have hα_orth : α (1 - P) * α P = 0 := by
      rw [← map_mul, (by simpa only [hPc.2.star_eq] using hP.complement_mul : (1 - P) * P = 0),
        map_zero]
    calc R * α P * R = (P * α P * α P + (1 - P) * α (1 - P) * α P) * R := by
          simp only [R, add_mul]
      _ = (P * α P) * R := by
          rw [mul_assoc P, hαPP, mul_assoc (1 - P), hα_orth, mul_zero, add_zero]
      _ = P * α P := by
          simp only [R, mul_add, hR12, add_zero, (by simpa only [hR1.2.star_eq] using hR1.1)]
  have hR_both : R * (P * α P) * R = P * α P := by
    have hL : R * (P * α P) = P * α P := by
      simp only [R, add_mul, hR21, add_zero, (by simpa only [hR1.2.star_eq] using hR1.1)]
    have hR' : (P * α P) * R = P * α P := by
      simp only [R, mul_add, hR12, add_zero, (by simpa only [hR1.2.star_eq] using hR1.1)]
    rw [hL, hR']
  have hcov_ψ : B.scaleCov ψ α P ≠ 0 := by
    unfold scaleCov
    change (ω R)⁻¹ * ω (R * (P * α P) * R) -
      ((ω R)⁻¹ * ω (R * P * R)) * ((ω R)⁻¹ * ω (R * α P * R)) ≠ 0
    rw [hR_both, hRP, hRαP]
    set a := (ω R)⁻¹ * ω (P * α P)
    have ha_ne0 : a ≠ 0 := by
      have hpa : ω (P * α P) = ω P * ω P := hP_indep P
      have hωP_ne : ω P ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hωP_pos; exact lt_irrefl 0 hωP_pos
      exact mul_ne_zero (inv_ne_zero hωR_ne) (by rw [hpa]; exact mul_ne_zero hωP_ne hωP_ne)
    have ha_ne1 : a ≠ 1 := by
      intro h1'
      have heq : ω (P * α P) = ω R := by
        have hm := congrArg (ω R * ·) h1'
        simpa [a, ← mul_assoc, mul_inv_cancel₀ hωR_ne] using hm
      rw [hP_indep P, hωR] at heq
      have hQ0 : ω (1 - P) * ω (1 - P) = 0 := by linear_combination -heq
      have hQ_ne : ω (1 - P) ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hωP_lt; linarith
      exact mul_ne_zero hQ_ne hQ_ne hQ0
    have hfac : a - a * a = a * (1 - a) := by ring
    rw [hfac]
    exact mul_ne_zero ha_ne0 (sub_ne_zero.mpr ha_ne1.symm)
  exact ⟨ω, ψ, α, P, hω1, hfaith, hψ1, hα_ns, hP, hcov_ω, hcov_ψ⟩

/-- `B` admits states `ω`, `ψ`, a non-surjective scale endomorphism `α`, a unital positive
coarse-graining left inverse `E`, a transfer operator `T`, and a projection `P` such that pulling
back along `α` shifts the `P`-weight between `(ω P).re` and `(ω (1 - P)).re`. -/
theorem exists_scale_endomorphism_flow_witness :
    ∃ (ω ψ : B.Alg →ₚ[ℂ] ℂ) (α : B.Alg →⋆ₐ[ℂ] B.Alg) (E : B.Alg →ₚ[ℂ] B.Alg)
      (T : B.Alg →L[ℂ] B.Alg) (P : B.Alg),
      ω 1 = 1 ∧ IsFaithful ω ∧ ψ 1 = 1 ∧
      ¬ Function.Surjective α ∧
      E 1 = 1 ∧ posMapEndComp E (starAlgHomPosMap α) = starAlgHomPosMap (StarAlgHom.id ℂ B.Alg) ∧
      B.rgPullback E ω = ω ∧
      1 < (ω (T 1)).re ∧
      IsProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      0 < (ω P).re ∧ (ω P).re < (ω (1 - P)).re ∧
      (ω P).re < (pullbackPosMap α ψ P).re ∧
      (pullbackPosMap α ψ P).re < (ω (1 - P)).re := by
  have conj_nonneg : ∀ (a : B.Alg) {x : B.Alg}, (0 : B.Alg) ≤ x → (0 : B.Alg) ≤ star a * x * a := by
    intro a x hx
    rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hx
    rcases hx with ⟨y, rfl⟩
    have h : star a * (star y * y) * a = star (y * a) * (y * a) := by
      rw [star_mul]; simp only [mul_assoc]
    rw [h]; exact star_mul_self_nonneg _
  rcases B.exists_asymmetric_coarse_machinery with
    ⟨ω, α, E, T, P, hω1, hfaith, hα_ns, hE1, hE_left, hω_α_eq, hω_fix,
      hT_ω, hP, hP0, hP1, hωP_pos, hωP_lt, _, _, _, _⟩
  have hω_α : ∀ x : B.Alg, ω (α x) = ω x := fun x ↦
    congrArg (fun φ : B.Alg →ₚ[ℂ] ℂ ↦ φ x) hω_α_eq
  have hαP : IsProjection (α P) :=
    ⟨by rw [← map_star, ← map_mul, hP.1], by change star (α P) = α P; rw [← map_star, hP.2.star_eq]⟩
  have hωαP_pos : 0 < (ω (α P)).re := by rwa [hω_α]
  have hωαP_ne : ω (α P) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hωαP_pos; exact lt_irrefl 0 hωαP_pos
  have hωαP_re : ω (α P) = ((ω (α P)).re : ℂ) := proj_state_re ω hαP
  have hsum_re : (ω P).re + (ω (1 - P)).re = 1 := by
    have h := congrArg Complex.re (by rw [← map_add, add_sub_cancel, hω1] : ω P + ω (1 - P) = 1)
    simpa using h
  let Qα : B.Alg := 1 - α P
  have hQα : IsProjection Qα := hαP.complement
  have hωQα_pos : 0 < (ω Qα).re := by
    have heq : ω Qα = ω (1 - P) := by simp [Qα, map_sub, hω1, hω_α]
    rw [heq]; linarith
  have hωQα_ne : ω Qα ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hωQα_pos; exact lt_irrefl 0 hωQα_pos
  have hωQα_re : ω Qα = ((ω Qα).re : ℂ) := proj_state_re ω hQα
  let ψ : B.Alg →ₚ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ ((1 / 2 : ℝ) : ℂ) * ((ω (α P))⁻¹ * ω (α P * x * α P)) +
            ((1 / 2 : ℝ) : ℂ) * ((ω Qα)⁻¹ * ω (Qα * x * Qα))
          map_add' := fun x y ↦ by simp only [mul_add, add_mul, map_add]; ring
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
            ring }
      monotone' := fun x y hxy ↦ by
        have hsub : (0 : B.Alg) ≤ y - x := sub_nonneg.mpr hxy
        have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
          rw [Complex.nonneg_iff]; exact ⟨by norm_num, rfl⟩
        have hinv1 : (0 : ℂ) ≤ (ω (α P))⁻¹ := by
          rw [hωαP_re, ← Complex.ofReal_inv, Complex.nonneg_iff]
          exact ⟨inv_nonneg.mpr hωαP_pos.le, rfl⟩
        have hinv2 : (0 : ℂ) ≤ (ω Qα)⁻¹ := by
          rw [hωQα_re, ← Complex.ofReal_inv, Complex.nonneg_iff]
          exact ⟨inv_nonneg.mpr hωQα_pos.le, rfl⟩
        have hd : (((1 / 2 : ℝ) : ℂ) * ((ω (α P))⁻¹ * ω (α P * y * α P)) +
            ((1 / 2 : ℝ) : ℂ) * ((ω Qα)⁻¹ * ω (Qα * y * Qα))) -
            (((1 / 2 : ℝ) : ℂ) * ((ω (α P))⁻¹ * ω (α P * x * α P)) +
            ((1 / 2 : ℝ) : ℂ) * ((ω Qα)⁻¹ * ω (Qα * x * Qα))) =
            ((1 / 2 : ℝ) : ℂ) * ((ω (α P))⁻¹ * ω (α P * (y - x) * α P)) +
            ((1 / 2 : ℝ) : ℂ) * ((ω Qα)⁻¹ * ω (Qα * (y - x) * Qα)) := by
          simp only [mul_sub, sub_mul, map_sub]; ring
        exact sub_nonneg.mp (by
          rw [hd]
          exact add_nonneg
            (mul_nonneg hhalf (mul_nonneg hinv1 (posMap_nonneg ω
              (by simpa only [hαP.2.star_eq] using conj_nonneg (α P) hsub))))
            (mul_nonneg hhalf (mul_nonneg hinv2 (posMap_nonneg ω
              (by simpa only [hQα.2.star_eq] using conj_nonneg Qα hsub))))) }
  have hψ1 : ψ 1 = 1 := by
    change ((1 / 2 : ℝ) : ℂ) * ((ω (α P))⁻¹ * ω (α P * 1 * α P)) +
      ((1 / 2 : ℝ) : ℂ) * ((ω Qα)⁻¹ * ω (Qα * 1 * Qα)) = 1
    have hαPsq : α P * α P = α P := by simpa only [hαP.2.star_eq] using hαP.1
    have hQαsq : Qα * Qα = Qα := by simpa only [hQα.2.star_eq] using hQα.1
    rw [mul_one, mul_one, hαPsq, hQαsq,
      inv_mul_cancel₀ hωαP_ne, inv_mul_cancel₀ hωQα_ne]
    norm_num
  have hψαP : (pullbackPosMap α ψ P).re = (1 / 2 : ℝ) := by
    have hval : pullbackPosMap α ψ P = ((1 / 2 : ℝ) : ℂ) := by
      change ((1 / 2 : ℝ) : ℂ) * ((ω (α P))⁻¹ * ω (α P * α P * α P)) +
        ((1 / 2 : ℝ) : ℂ) * ((ω Qα)⁻¹ * ω (Qα * α P * Qα)) = _
      have horth : Qα * α P = 0 := by
        dsimp only [Qα]; simpa only [hαP.complement.2.star_eq] using hαP.complement_mul
      have hαPsq : α P * α P = α P := by simpa only [hαP.2.star_eq] using hαP.1
      rw [hαPsq, hαPsq, inv_mul_cancel₀ hωαP_ne,
        horth, zero_mul, map_zero, mul_zero, mul_zero, add_zero, mul_one]
    rw [hval, Complex.ofReal_re]
  exact ⟨ω, ψ, α, E, T, P, hω1, hfaith, hψ1, hα_ns, hE1, hE_left, hω_fix,
    hT_ω, hP, hP0, hP1, hωP_pos, hωP_lt,
    by rw [hψαP]; linarith, by rw [hψαP]; linarith⟩

end RGWitnesses

section ChoquetAndLyapunov

variable (B : BoundedSystem.{u})

/-- Any convex mixture `ω_mix` with relational weight `ρ (T 1) ∈ (0, 1)` of two distinct states
`ω₁, ω₂` carries a positive degree-zero variance on any element `x` separated by `ω₁` and `ω₂`, and
remains invariant under `rgPullback E` when `ω₁, ω₂` are `E`-fixed. -/
theorem choquet_mixture_frozen_mode (E : B.Alg →ₚ[ℂ] B.Alg) (T : B.Alg →L[ℂ] B.Alg)
    {ρ ω₁ ω₂ ω_mix : B.Alg →ₚ[ℂ] ℂ}
    (hω₁1 : ω₁ 1 = 1) (hω₂1 : ω₂ 1 = 1)
    (hfix_mix : B.rgPullback E ω_mix = ω_mix)
    (hT_real : ρ (T 1) = ((ρ (T 1)).re : ℂ))
    (hT_pos : 0 < (ρ (T 1)).re) (hT_lt1 : (ρ (T 1)).re < 1)
    {x : B.Alg}
    (hmix_x : ω_mix x = ρ (T 1) * ω₁ x + (1 - ρ (T 1)) * ω₂ x)
    (hmix_xx : ω_mix (star x * x) =
      ρ (T 1) * ω₁ (star x * x) + (1 - ρ (T 1)) * ω₂ (star x * x))
    (hsep : ω₁ x ≠ ω₂ x) :
    B.rgPullback E ω_mix = ω_mix ∧
      0 < (ω_mix (star x * x) - star (ω_mix x) * ω_mix x).re := by
  have hcs : ∀ (φ : B.Alg →ₚ[ℂ] ℂ), φ 1 = 1 →
      (star (φ x) * φ x).re ≤ (φ (star x * x)).re := by
    intro φ hφ1
    let y : B.Alg := x - (φ x) • (1 : B.Alg)
    have hnn : (0 : ℂ) ≤ φ (star y * y) := posMap_nonneg φ (star_mul_self_nonneg y)
    have hre : 0 ≤ (φ (star y * y)).re := (Complex.nonneg_iff.mp hnn).1
    have hexp : φ (star y * y) = φ (star x * x) - star (φ x) * φ x := by
      dsimp only [y]
      simp only [star_sub, star_smul, star_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, map_sub, map_smul, hφ1, smul_eq_mul, posMap_star φ x]
      ring
    rw [hexp, Complex.sub_re, sub_nonneg] at hre
    exact hre
  have hcs1 := hcs ω₁ hω₁1
  have hcs2 := hcs ω₂ hω₂1
  set t : ℝ := (ρ (T 1)).re
  have h1t_pos : 0 < 1 - t := sub_pos.mpr hT_lt1
  have ht1t_pos : 0 < t * (1 - t) := mul_pos hT_pos h1t_pos
  have hvar_pos : 0 < (ω_mix (star x * x) - star (ω_mix x) * ω_mix x).re := by
    let z₁ : ℂ := ω₁ x
    let z₂ : ℂ := ω₂ x
    have hdiff_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hsep
    have hnorm_pos : 0 < (star (z₁ - z₂) * (z₁ - z₂)).re := by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      have hsq : (z₁ - z₂).re * (z₁ - z₂).re + (z₁ - z₂).im * (z₁ - z₂).im > 0 := by
        by_contra hle
        push Not at hle
        have hre0 : (z₁ - z₂).re = 0 := by
          nlinarith [sq_nonneg (z₁ - z₂).re, sq_nonneg (z₁ - z₂).im]
        have him0 : (z₁ - z₂).im = 0 := by
          nlinarith [sq_nonneg (z₁ - z₂).re, sq_nonneg (z₁ - z₂).im]
        exact hdiff_ne (Complex.ext hre0 him0)
      linarith
    have hid : (t : ℂ) * (star z₁ * z₁) + ((1 - t : ℝ) : ℂ) * (star z₂ * z₂) -
        star ((t : ℂ) * z₁ + ((1 - t : ℝ) : ℂ) * z₂) *
          ((t : ℂ) * z₁ + ((1 - t : ℝ) : ℂ) * z₂) =
        ((t * (1 - t) : ℝ) : ℂ) * (star (z₁ - z₂) * (z₁ - z₂)) := by
      simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hid_re := congrArg Complex.re hid
    have h1T : (1 : ℂ) - ρ (T 1) = ((1 - t : ℝ) : ℂ) := by
      rw [hT_real]; push_cast; rfl
    have hmid_re : (ω_mix (star x * x)).re =
        t * (ω₁ (star x * x)).re + (1 - t) * (ω₂ (star x * x)).re := by
      rw [hmix_xx, h1T, hT_real]
      simp [Complex.add_re, Complex.mul_re]
    have hprod_re : (star (ω_mix x) * ω_mix x).re =
        (star ((t : ℂ) * z₁ + ((1 - t : ℝ) : ℂ) * z₂) *
          ((t : ℂ) * z₁ + ((1 - t : ℝ) : ℂ) * z₂)).re := by
      rw [hmix_x, h1T, hT_real]
    rw [Complex.sub_re, hmid_re, hprod_re]
    have hge : t * (star z₁ * z₁).re + (1 - t) * (star z₂ * z₂).re ≤
        t * (ω₁ (star x * x)).re + (1 - t) * (ω₂ (star x * x)).re := by
      nlinarith [hT_pos.le, h1t_pos.le]
    have hR : (((t * (1 - t) : ℝ) : ℂ) * (star (z₁ - z₂) * (z₁ - z₂))).re =
        (t * (1 - t)) * (star (z₁ - z₂) * (z₁ - z₂)).re := by simp [Complex.mul_re]
    have hL : ((t : ℂ) * (star z₁ * z₁) + ((1 - t : ℝ) : ℂ) * (star z₂ * z₂) -
        star ((t : ℂ) * z₁ + ((1 - t : ℝ) : ℂ) * z₂) *
          ((t : ℂ) * z₁ + ((1 - t : ℝ) : ℂ) * z₂)).re =
        t * (star z₁ * z₁).re + (1 - t) * (star z₂ * z₂).re -
          (star ((t : ℂ) * z₁ + ((1 - t : ℝ) : ℂ) * z₂) *
            ((t : ℂ) * z₁ + ((1 - t : ℝ) : ℂ) * z₂)).re := by
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
    rw [hL, hR] at hid_re
    have hpos_prod : 0 < (t * (1 - t)) * (star (z₁ - z₂) * (z₁ - z₂)).re :=
      mul_pos ht1t_pos hnorm_pos
    linarith
  exact ⟨hfix_mix, hvar_pos⟩

/-- Stationary Lyapunov operator `B_op ∘ C_op + C_op ∘ B_op` on bounded linear maps. -/
noncomputable def lyapunovOp (B_op C_op : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg :=
  B_op.comp C_op + C_op.comp B_op

/-- Any coarse-graining projection `E` and fluctuating covariance `C` (`E ∘ C = 0`, `C ∘ E = 0`)
have vanishing kept-block Lyapunov residual `lyapunovOp E C x = 0`. -/
theorem lyapunovOp_zero_on_ker {E C : B.Alg →L[ℂ] B.Alg}
    (hEC : E.comp C = 0) (hCE : C.comp E = 0) (x : B.Alg) :
    B.lyapunovOp E C x = 0 := by
  unfold lyapunovOp
  change (E.comp C) x + (C.comp E) x = 0
  rw [hEC, hCE, zero_apply, add_zero]

/-- `lyapunovOp` is covariant under intertwining `*-algebra` homomorphisms `Φ`. -/
theorem lyapunovOp_starAlgHom_intertwine (Φ : B.Alg →⋆ₐ[ℂ] B.Alg)
    {B_op C_op B_op' C_op' : B.Alg →L[ℂ] B.Alg}
    (hB : B_op'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp B_op)
    (hC : C_op'.comp (starAlgHomCLM Φ) = (starAlgHomCLM Φ).comp C_op) (x : B.Alg) :
    B.lyapunovOp B_op' C_op' (Φ x) = Φ (B.lyapunovOp B_op C_op x) := by
  have hB' : ∀ y : B.Alg, B_op' (Φ y) = Φ (B_op y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hB
  have hC' : ∀ y : B.Alg, C_op' (Φ y) = Φ (C_op y) := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hC
  unfold lyapunovOp
  change B_op' (C_op' (Φ x)) + C_op' (B_op' (Φ x)) = Φ (B_op (C_op x) + C_op (B_op x))
  rw [hC', hB', hB', hC', map_add]

end ChoquetAndLyapunov

end BoundedSystem
