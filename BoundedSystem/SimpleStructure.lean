module

public import BoundedSystem.Projections
public import Mathlib.RingTheory.SimpleRing.Basic

/-!
This module derives the intrinsic full-matrix structure of `B.Alg` unconditionally for and and every
`BoundedSystem` `B`:

- Pure polynomial functional calculus on self-adjoint elements via `charpoly` and Lagrange
  interpolation shows that every minimal projection `e` has 1-dimensional corner
  `e * B.Alg * e = ℂ • e`.
- Strong induction on left-ideal dimension decomposes `1` into a finite orthogonal family of minimal
  projections, which `B.trivial_center` and `B.tracial` connect into a complete system of matrix
  units `E : Fin n → Fin n → B.Alg` (`exists_matrixUnits`).
- `B.Alg` is a simple ring (`IsSimpleRing B.Alg`), admitting no nontrivial two-sided ideals and no
  proper quotient algebras.
- All-depth uniqueness of the normalized tracial state (`tracial_unique`), automatic invariance of
  `B.tracial` under every unital algebra endomorphism (`tracial_end_inv`), and perfect-square
  complex dimension (`exists_finrank_eq_sq`).
-/

@[expose] public section

open scoped ComplexOrder

universe u

namespace BoundedSystem

variable (B : BoundedSystem.{u})

private theorem eq_zero_of_isSelfAdjoint_of_pow_eq_zero {x : B.Alg} (hx : IsSelfAdjoint x)
    {m : ℕ} (hm : x ^ m = 0) : x = 0 := by
  have hnorm_pow : ∀ k : ℕ, ‖x ^ (2 ^ k)‖ = ‖x‖ ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsq : x ^ (2 ^ (k + 1)) = star (x ^ (2 ^ k)) * x ^ (2 ^ k) := by
        rw [pow_succ, pow_mul, sq, (hx.pow (2 ^ k)).star_eq]
      rw [hsq, CStarRing.norm_star_mul_self, ih, pow_succ, pow_mul, sq]
  have hk : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
  have hpow0 : x ^ (2 ^ m) = 0 := by
    rw [← Nat.add_sub_of_le hk, pow_add, hm, zero_mul]
  have hnk : ‖x‖ ^ (2 ^ m) = 0 := by rw [← hnorm_pow m, hpow0, norm_zero]
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnk)

private theorem star_eq_self_of_mem_charpoly_roots {a : B.Alg} (ha : IsSelfAdjoint a) {μ : ℂ}
    (hμ : μ ∈ (Algebra.lmul ℂ B.Alg a).charpoly.roots) : star μ = μ := by
  let b := Module.Free.chooseBasis ℂ B.Alg
  let f : Module.End ℂ B.Alg := Algebra.lmul ℂ B.Alg a
  let M := LinearMap.toMatrix b b f
  have hchar_eq : f.charpoly = M.charpoly := rfl
  have hroot : f.charpoly.IsRoot μ := (Polynomial.mem_roots f.charpoly_monic.ne_zero).mp hμ
  have hdet0 : (Matrix.scalar (Module.Free.ChooseBasisIndex ℂ B.Alg) μ - M).det = 0 := by
    have hev := hroot
    rw [Polynomial.IsRoot, hchar_eq, Matrix.eval_charpoly] at hev
    exact hev
  let g : Module.End ℂ B.Alg := μ • (1 : Module.End ℂ B.Alg) - f
  have hmat_g : LinearMap.toMatrix b b g =
      Matrix.scalar (Module.Free.ChooseBasisIndex ℂ B.Alg) μ - M := by
    change LinearMap.toMatrix b b (μ • (1 : Module.End ℂ B.Alg) - f) = _
    rw [map_sub, map_smul, LinearMap.toMatrix_one]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hex : ∃ v : B.Alg, v ≠ 0 ∧ g v = 0 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun v hv ↦ by
      by_contra hv0
      exact hno v hv0 hv
    have hbij : Function.Bijective g := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : B.Alg ≃ₗ[ℂ] B.Alg := LinearEquiv.ofBijective g hbij
    have hunit_g : IsUnit g :=
      ⟨⟨g, e.symm.toLinearMap, by ext x; exact e.apply_symm_apply x,
        by ext x; exact e.symm_apply_apply x⟩, rfl⟩
    have hunit_M : IsUnit (LinearMap.toMatrix b b g) :=
      hunit_g.map (LinearMap.toMatrixAlgEquiv b).toRingHom
    have hdet_u : IsUnit (LinearMap.toMatrix b b g).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit_M
    rw [hmat_g, hdet0] at hdet_u
    exact not_isUnit_zero hdet_u
  rcases hex with ⟨v, hv0, hgv⟩
  have hav : a * v = μ • v := by
    have hsub : μ • v - a * v = 0 := hgv
    exact (sub_eq_zero.mp hsub).symm
  have h1 : star v * (a * v) = μ • (star v * v) := by
    rw [hav, mul_smul_comm]
  have h2 : star (star v * (a * v)) = μ • (star v * v) := by
    rw [star_mul, star_mul, star_star, ha.star_eq, mul_assoc, h1]
  have h3 : star (star v * (a * v)) = (star μ) • (star v * v) := by
    rw [h1, star_smul, star_mul, star_star]
  have hdiff : (star μ - μ) • (star v * v) = 0 := by
    rw [sub_smul, ← h3, ← h2, sub_self]
  have hsv : star v * v ≠ 0 := by
    intro h0
    have hn : ‖v‖ * ‖v‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact hv0 (norm_eq_zero.mp (mul_self_eq_zero.mp hn))
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hsv)

private theorem aeval_prod_roots_eq_zero {a : B.Alg} (ha : IsSelfAdjoint a) :
    Polynomial.aeval a
      (∏ r ∈ (Algebra.lmul ℂ B.Alg a).charpoly.roots.toFinset,
        (Polynomial.X - Polynomial.C r)) = 0 := by
  let f : Module.End ℂ B.Alg := Algebra.lmul ℂ B.Alg a
  let P : Polynomial ℂ := f.charpoly
  let S : Finset ℂ := P.roots.toFinset
  let R : Polynomial ℂ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hP_prod : P = (P.roots.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod :=
    Polynomial.Splits.eq_prod_roots_of_monic hsplit f.charpoly_monic
  have hdvd_gen : ∀ m : Multiset ℂ, (∀ r ∈ m, r ∈ S) →
      (m.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod ∣ R ^ m.card := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons r m ih =>
      intro hm
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      have hr : Polynomial.X - Polynomial.C r ∣ R :=
        Finset.dvd_prod_of_mem _ (hm r (Multiset.mem_cons_self r m))
      have hm' : (m.map fun z : ℂ ↦ Polynomial.X - Polynomial.C z).prod ∣ R ^ m.card :=
        ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)
      exact mul_dvd_mul hr hm'
  have hdvd : P ∣ R ^ P.roots.card := by
    conv_lhs => rw [hP_prod]
    exact hdvd_gen P.roots fun r hr ↦ Multiset.mem_toFinset.mpr hr
  have haeval_P : Polynomial.aeval a P = 0 := by
    have h1 := LinearMap.aeval_self_charpoly f
    have h2 : Polynomial.aeval f P = Algebra.lmul ℂ B.Alg (Polynomial.aeval a P) :=
      Polynomial.aeval_algHom_apply (Algebra.lmul ℂ B.Alg) a P
    have h3 := congrArg (fun g : Module.End ℂ B.Alg ↦ g 1) (h2.symm.trans h1)
    simpa using h3
  rcases hdvd with ⟨T, hT⟩
  have hpow0 : (Polynomial.aeval a R) ^ P.roots.card = 0 := by
    rw [← map_pow, hT, map_mul, haeval_P, zero_mul]
  have hsa_R : IsSelfAdjoint (Polynomial.aeval a R) := by
    have hcomm : ∀ (Tset : Finset ℂ),
        (∀ r ∈ Tset, star r = r) →
        IsSelfAdjoint (Polynomial.aeval a (∏ r ∈ Tset, (Polynomial.X - Polynomial.C r))) := by
      intro Tset
      induction Tset using Finset.induction_on with
      | empty => intro _; simp [IsSelfAdjoint]
      | insert r s hrs ih =>
        intro hreal
        rw [Finset.prod_insert hrs, map_mul]
        have hr : star r = r := hreal r (Finset.mem_insert_self r s)
        have hsa_fac : IsSelfAdjoint (Polynomial.aeval a (Polynomial.X - Polynomial.C r)) := by
          rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
          change star (a - r • (1 : B.Alg)) = a - r • (1 : B.Alg)
          rw [star_sub, ha.star_eq, star_smul, star_one, hr]
        have hsa_rest :
            IsSelfAdjoint (Polynomial.aeval a (∏ z ∈ s, (Polynomial.X - Polynomial.C z))) :=
          ih fun z hz ↦ hreal z (Finset.mem_insert_of_mem hz)
        have hmul_comm :
            Polynomial.aeval a (Polynomial.X - Polynomial.C r) *
              Polynomial.aeval a (∏ z ∈ s, (Polynomial.X - Polynomial.C z)) =
            Polynomial.aeval a (∏ z ∈ s, (Polynomial.X - Polynomial.C z)) *
              Polynomial.aeval a (Polynomial.X - Polynomial.C r) := by
          rw [← map_mul, mul_comm, map_mul]
        change star _ = _
        rw [star_mul, hsa_rest.star_eq, hsa_fac.star_eq, ← hmul_comm]
    exact hcomm S fun r hr ↦
      B.star_eq_self_of_mem_charpoly_roots ha (Multiset.mem_toFinset.mp hr)
  exact B.eq_zero_of_isSelfAdjoint_of_pow_eq_zero hsa_R hpow0

private def IsMinProj (e : B.Alg) : Prop :=
  IsProjection e ∧ e ≠ 0 ∧ ∀ q : B.Alg, IsProjection q → q * e = q → q = 0 ∨ q = e

private theorem corner_selfAdjoint_eq_smul_of_isMinProj {e a : B.Alg}
    (he : B.IsMinProj e) (ha : IsSelfAdjoint a) (hea : e * a = a) (hae : a * e = a) :
    ∃ c : ℂ, a = c • e := by
  let f : Module.End ℂ B.Alg := Algebra.lmul ℂ B.Alg a
  let P : Polynomial ℂ := f.charpoly
  let S : Finset ℂ := P.roots.toFinset
  let R : Polynomial ℂ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  have hS_nonempty : S.Nonempty := by
    have hsplit : P.Splits := IsAlgClosed.splits P
    have hdim_pos : 0 < Module.finrank ℂ B.Alg := Module.finrank_pos
    let b := Module.Free.chooseBasis ℂ B.Alg
    have hdeg : P.natDegree = Module.finrank ℂ B.Alg := by
      change (LinearMap.toMatrix b b f).charpoly.natDegree = _
      rw [Matrix.charpoly_natDegree_eq_dim, Module.finrank_eq_card_chooseBasisIndex]
    have hcard_pos : 0 < P.roots.card := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hdeg]
      exact hdim_pos
    rcases Multiset.card_pos_iff_exists_mem.mp hcard_pos with ⟨r, hr⟩
    exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
  let L : ℂ → Polynomial ℂ := fun r₀ ↦
    ∏ r ∈ S.erase r₀, Polynomial.C ((r₀ - r)⁻¹) * (Polynomial.X - Polynomial.C r)
  have hL_eval_self : ∀ r₀ ∈ S, Polynomial.eval r₀ (L r₀) = 1 := by
    intro r₀ _
    change Polynomial.evalRingHom r₀ (L r₀) = 1
    dsimp only [L]
    rw [map_prod]
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hne : r₀ - r ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hr).symm
    simp [inv_mul_cancel₀ hne]
  have hL_eval_ne : ∀ r₀ ∈ S, ∀ r ∈ S, r ≠ r₀ → Polynomial.eval r (L r₀) = 0 := by
    intro r₀ _ r hr hne
    change Polynomial.evalRingHom r (L r₀) = 0
    dsimp only [L]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hr⟩) (by simp)
  have hL_sum : ∑ r₀ ∈ S, L r₀ = 1 := by
    let Q : Polynomial ℂ := (∑ r₀ ∈ S, L r₀) - 1
    have hQ_eval : ∀ r ∈ S, Q.IsRoot r := by
      intro r hr
      change Polynomial.evalRingHom r ((∑ r₀ ∈ S, L r₀) - 1) = 0
      rw [map_sub, map_sum, map_one, Finset.sum_eq_single r]
      · change Polynomial.eval r (L r) - 1 = 0
        rw [hL_eval_self r hr, sub_self]
      · intro r₀ hr₀ hne
        exact hL_eval_ne r₀ hr₀ r hr (Ne.symm hne)
      · intro hmem; exact absurd hr hmem
    have hL_deg : ∀ r₀ ∈ S, (L r₀).natDegree ≤ S.card - 1 := by
      intro r₀ hr₀
      dsimp only [L]
      calc
        (∏ r ∈ S.erase r₀, Polynomial.C ((r₀ - r)⁻¹) * (Polynomial.X - Polynomial.C r)).natDegree
          ≤ ∑ r ∈ S.erase r₀,
              (Polynomial.C ((r₀ - r)⁻¹) * (Polynomial.X - Polynomial.C r)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _r ∈ S.erase r₀, 1 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            calc
              (Polynomial.C ((r₀ - r)⁻¹) * (Polynomial.X - Polynomial.C r)).natDegree
                ≤ (Polynomial.C ((r₀ - r)⁻¹)).natDegree +
                  (Polynomial.X - Polynomial.C r).natDegree := Polynomial.natDegree_mul_le
              _ = 1 := by simp
        _ = (S.erase r₀).card := by simp
        _ = S.card - 1 := Finset.card_erase_of_mem hr₀
    have hsum_deg : (∑ r₀ ∈ S, L r₀).natDegree ≤ S.card - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le S L hL_deg
    have hQ_deg : Q.natDegree ≤ S.card - 1 := by
      calc
        Q.natDegree ≤ max (∑ r₀ ∈ S, L r₀).natDegree (1 : Polynomial ℂ).natDegree :=
          Polynomial.natDegree_sub_le _ _
        _ = (∑ r₀ ∈ S, L r₀).natDegree := by simp
        _ ≤ S.card - 1 := hsum_deg
    have hQ0 : Q = 0 := by
      by_contra hne
      have hsub : S ⊆ Q.roots.toFinset := fun r hr ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hQ_eval r hr))
      have hle : S.card ≤ S.card - 1 :=
        calc
          S.card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
          _ ≤ Q.natDegree := Polynomial.card_roots' Q
          _ ≤ S.card - 1 := hQ_deg
      have hpos : 0 < S.card := Finset.Nonempty.card_pos hS_nonempty
      omega
    exact sub_eq_zero.mp hQ0
  have hL_eig : ∀ r₀ ∈ S, a * Polynomial.aeval a (L r₀) = r₀ • Polynomial.aeval a (L r₀) := by
    intro r₀ hr₀
    have hpoly : (Polynomial.X - Polynomial.C r₀) * L r₀ =
        (∏ r ∈ S.erase r₀, Polynomial.C ((r₀ - r)⁻¹)) * R := by
      dsimp only [L, R]
      rw [Finset.prod_mul_distrib, ← mul_assoc, mul_comm (Polynomial.X - Polynomial.C r₀),
        mul_assoc, Finset.mul_prod_erase S (fun r ↦ Polynomial.X - Polynomial.C r) hr₀]
    have h0 : Polynomial.aeval a ((Polynomial.X - Polynomial.C r₀) * L r₀) = 0 := by
      rw [hpoly, map_mul, B.aeval_prod_roots_eq_zero ha, mul_zero]
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      sub_mul, smul_mul_assoc, one_mul] at h0
    exact sub_eq_zero.mp h0
  have haeval_mul_eig : ∀ r₀ ∈ S, ∀ T : Polynomial ℂ,
      Polynomial.aeval a T * Polynomial.aeval a (L r₀) =
        (Polynomial.eval r₀ T) • Polynomial.aeval a (L r₀) := by
    intro r₀ hr₀ T
    induction T using Polynomial.induction_on with
    | C c => simp [Algebra.algebraMap_eq_smul_one]
    | add p q ihp ihq => simp [map_add, add_mul, ihp, ihq, add_smul]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, mul_assoc, hL_eig r₀ hr₀,
        mul_smul_comm, ih, smul_smul]
      congr 1
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
      ring
  have hL_idemp : ∀ r₀ ∈ S,
      Polynomial.aeval a (L r₀) * Polynomial.aeval a (L r₀) = Polynomial.aeval a (L r₀) := by
    intro r₀ hr₀
    rw [haeval_mul_eig r₀ hr₀ (L r₀), hL_eval_self r₀ hr₀, one_smul]
  have hL_sa : ∀ r₀ ∈ S, IsSelfAdjoint (Polynomial.aeval a (L r₀)) := by
    intro r₀ hr₀
    have hr0_real : star r₀ = r₀ :=
      B.star_eq_self_of_mem_charpoly_roots ha (Multiset.mem_toFinset.mp hr₀)
    have hcomm_prod : ∀ (Tset : Finset ℂ), (∀ r ∈ Tset, star r = r) →
        IsSelfAdjoint (Polynomial.aeval a
          (∏ r ∈ Tset, Polynomial.C ((r₀ - r)⁻¹) * (Polynomial.X - Polynomial.C r))) := by
      intro Tset
      induction Tset using Finset.induction_on with
      | empty => intro _; simp [IsSelfAdjoint]
      | insert r s hrs ih =>
        intro hreal
        rw [Finset.prod_insert hrs, map_mul]
        have hr : star r = r := hreal r (Finset.mem_insert_self r s)
        have hsa_fac : IsSelfAdjoint
            (Polynomial.aeval a
              (Polynomial.C ((r₀ - r)⁻¹) * (Polynomial.X - Polynomial.C r))) := by
          simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one]
          change star (((r₀ - r)⁻¹ • (1 : B.Alg)) * (a - r • (1 : B.Alg))) =
            ((r₀ - r)⁻¹ • (1 : B.Alg)) * (a - r • (1 : B.Alg))
          rw [smul_mul_assoc, one_mul, star_smul, star_sub, ha.star_eq, star_smul, star_one, hr,
            star_inv₀, star_sub, hr0_real, hr]
        have hsa_rest := ih fun z hz ↦ hreal z (Finset.mem_insert_of_mem hz)
        have hmul_comm :
            Polynomial.aeval a (Polynomial.C ((r₀ - r)⁻¹) * (Polynomial.X - Polynomial.C r)) *
              Polynomial.aeval a
                (∏ z ∈ s, Polynomial.C ((r₀ - z)⁻¹) * (Polynomial.X - Polynomial.C z)) =
            Polynomial.aeval a
                (∏ z ∈ s, Polynomial.C ((r₀ - z)⁻¹) * (Polynomial.X - Polynomial.C z)) *
              Polynomial.aeval a (Polynomial.C ((r₀ - r)⁻¹) * (Polynomial.X - Polynomial.C r)) := by
          rw [← map_mul, mul_comm, map_mul]
        change star _ = _
        rw [star_mul, hsa_rest.star_eq, hsa_fac.star_eq, ← hmul_comm]
    exact hcomm_prod (S.erase r₀) fun r hr ↦
      B.star_eq_self_of_mem_charpoly_roots ha
        (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hr))
  have he_comm : ∀ T : Polynomial ℂ, e * Polynomial.aeval a T = Polynomial.aeval a T * e := by
    intro T
    induction T using Polynomial.induction_on with
    | C c => simp [Algebra.algebraMap_eq_smul_one]
    | add p q ihp ihq => simp [map_add, mul_add, add_mul, ihp, ihq]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mul_assoc, ih, mul_assoc,
        hea, mul_assoc, hae]
  have hsum_e : ∑ r₀ ∈ S, e * Polynomial.aeval a (L r₀) = e := by
    rw [← Finset.mul_sum, ← map_sum, hL_sum, map_one, mul_one]
  have hex_nz : ∃ r₀ ∈ S, e * Polynomial.aeval a (L r₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ r₀ ∈ S, e * Polynomial.aeval a (L r₀) = 0 := Finset.sum_eq_zero hall
    rw [hsum_e] at h0
    exact he.2.1 h0
  rcases hex_nz with ⟨r₀, hr₀, hq_ne⟩
  let q : B.Alg := e * Polynomial.aeval a (L r₀)
  have hq_proj : IsProjection q := by
    refine ⟨?_, ?_⟩
    · calc
        q * q = e * (Polynomial.aeval a (L r₀) * e) * Polynomial.aeval a (L r₀) := by
          simp only [q, mul_assoc]
        _ = (e * e) * (Polynomial.aeval a (L r₀) * Polynomial.aeval a (L r₀)) := by
          rw [← he_comm (L r₀)]; simp only [mul_assoc]
        _ = q := by rw [he.1.1, hL_idemp r₀ hr₀]
    · change star (e * Polynomial.aeval a (L r₀)) = e * Polynomial.aeval a (L r₀)
      rw [star_mul, (hL_sa r₀ hr₀).star_eq, he.1.2.star_eq, ← he_comm (L r₀)]
  have hqe : q * e = q := by
    calc
      q * e = e * (Polynomial.aeval a (L r₀) * e) := by simp only [q, mul_assoc]
      _ = (e * e) * Polynomial.aeval a (L r₀) := by rw [← he_comm (L r₀), mul_assoc]
      _ = q := by rw [he.1.1]
  have hq_eq : q = e := (he.2.2 q hq_proj hqe).resolve_left hq_ne
  refine ⟨r₀, ?_⟩
  calc
    a = a * e := hae.symm
    _ = a * (e * Polynomial.aeval a (L r₀)) := congrArg (a * ·) hq_eq.symm
    _ = (a * e) * Polynomial.aeval a (L r₀) := by rw [mul_assoc]
    _ = a * Polynomial.aeval a (L r₀) := by rw [hae]
    _ = r₀ • Polynomial.aeval a (L r₀) := hL_eig r₀ hr₀
    _ = e * (r₀ • Polynomial.aeval a (L r₀)) := by rw [← hL_eig r₀ hr₀, ← mul_assoc, hea]
    _ = r₀ • q := by rw [mul_smul_comm]
    _ = r₀ • e := by rw [hq_eq]

private theorem corner_eq_smul_of_isMinProj {e : B.Alg} (he : B.IsMinProj e) (x : B.Alg) :
    ∃ c : ℂ, e * x * e = c • e := by
  let y : B.Alg := e * x * e
  let a : B.Alg := (2⁻¹ : ℂ) • (y + star y)
  let b : B.Alg := (-(2⁻¹ : ℂ) * Complex.I) • (y - star y)
  have hey : e * y = y := by simp only [y, ← mul_assoc, he.1.1]
  have hye : y * e = y := by simp only [y, mul_assoc, he.1.1]
  have hesy : e * star y = star y := by
    have h := congrArg star hye
    simpa [star_mul, he.1.2.star_eq] using h
  have hsye : star y * e = star y := by
    have h := congrArg star hey
    simpa [star_mul, he.1.2.star_eq] using h
  have hsa_a : IsSelfAdjoint a := by
    change star ((2⁻¹ : ℂ) • (y + star y)) = (2⁻¹ : ℂ) • (y + star y)
    rw [star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hsa_b : IsSelfAdjoint b := by
    have hcoeff : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      rw [star_mul, star_neg, star_inv₀, Complex.star_def, Complex.conj_I, map_ofNat]
      ring
    change star ((-(2⁻¹ : ℂ) * Complex.I) • (y - star y)) =
      (-(2⁻¹ : ℂ) * Complex.I) • (y - star y)
    rw [star_smul, star_sub, star_star, hcoeff, ← neg_sub y (star y), smul_neg,
      ← neg_smul, neg_mul]
  have hea : e * a = a := by simp only [a, mul_smul_comm, mul_add, hey, hesy]
  have hae : a * e = a := by simp only [a, smul_mul_assoc, add_mul, hye, hsye]
  have heb : e * b = b := by simp only [b, mul_smul_comm, mul_sub, hey, hesy]
  have hbe : b * e = b := by simp only [b, smul_mul_assoc, sub_mul, hye, hsye]
  rcases B.corner_selfAdjoint_eq_smul_of_isMinProj he hsa_a hea hae with ⟨ca, hca⟩
  rcases B.corner_selfAdjoint_eq_smul_of_isMinProj he hsa_b heb hbe with ⟨cb, hcb⟩
  refine ⟨ca + Complex.I * cb, ?_⟩
  have hy_decomp : y = a + Complex.I • b := by
    simp only [a, b, smul_smul, smul_add, smul_sub]
    have h1 : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      calc
        Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -(2⁻¹ : ℂ) * (-1) := by rw [Complex.I_mul_I]
        _ = (2⁻¹ : ℂ) := by ring
    rw [h1]
    have h2 : (2⁻¹ : ℂ) + (2⁻¹ : ℂ) = 1 := by norm_num
    calc
      y = (1 : ℂ) • y + (0 : ℂ) • star y := by simp
      _ = ((2⁻¹ : ℂ) + (2⁻¹ : ℂ)) • y + ((2⁻¹ : ℂ) - (2⁻¹ : ℂ)) • star y := by rw [h2, sub_self]
      _ = ((2⁻¹ : ℂ) • y + (2⁻¹ : ℂ) • star y) + ((2⁻¹ : ℂ) • y - (2⁻¹ : ℂ) • star y) := by
        rw [add_smul, sub_smul]; abel
  calc
    e * x * e = a + Complex.I • b := hy_decomp
    _ = ca • e + Complex.I • (cb • e) := by rw [hca, hcb]
    _ = (ca + Complex.I * cb) • e := by rw [smul_smul, add_smul]

private theorem exists_isMinProj_le {p : B.Alg} (hp : IsProjection p) (hp0 : p ≠ 0) :
    ∃ e : B.Alg, B.IsMinProj e ∧ e * p = e := by
  have haux : ∀ d : ℕ, ∀ p : B.Alg,
      Module.finrank ℂ (LinearMap.range (Algebra.lmul ℂ B.Alg p)) = d →
      IsProjection p → p ≠ 0 → ∃ e : B.Alg, B.IsMinProj e ∧ e * p = e := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p hdim hp hp0
      by_cases hmin : ∀ q : B.Alg, IsProjection q → q * p = q → q = 0 ∨ q = p
      · exact ⟨p, ⟨hp, hp0, hmin⟩, hp.1⟩
      · push Not at hmin
        rcases hmin with ⟨q, hq, hqp, hq0, hq_ne⟩
        have hpq : p * q = q := by
          have h := congrArg star hqp
          simpa [star_mul, hp.2.star_eq, hq.2.star_eq] using h
        have hle : LinearMap.range (Algebra.lmul ℂ B.Alg q) ≤
            LinearMap.range (Algebra.lmul ℂ B.Alg p) := by
          rintro _ ⟨x, rfl⟩
          refine ⟨q * x, ?_⟩
          change p * (q * x) = q * x
          rw [← mul_assoc, hpq]
        have hlt : LinearMap.range (Algebra.lmul ℂ B.Alg q) <
            LinearMap.range (Algebra.lmul ℂ B.Alg p) := by
          refine lt_of_le_of_ne hle fun heq ↦ hq_ne ?_
          have hp_mem : p ∈ LinearMap.range (Algebra.lmul ℂ B.Alg p) :=
            ⟨p, by change p * p = p; exact hp.1⟩
          rw [← heq] at hp_mem
          rcases hp_mem with ⟨y, hy⟩
          change q * y = p at hy
          have hqp' : q * p = p := by rw [← hy, ← mul_assoc, hq.1]
          exact hqp.symm.trans hqp'
        have hdim_lt : Module.finrank ℂ (LinearMap.range (Algebra.lmul ℂ B.Alg q)) < d := by
          rw [← hdim]
          exact Submodule.finrank_lt_finrank_of_lt hlt
        rcases ih _ hdim_lt q rfl hq hq0 with ⟨e, he_min, heq⟩
        refine ⟨e, he_min, ?_⟩
        calc
          e * p = (e * q) * p := by rw [heq]
          _ = e * (q * p) := by rw [mul_assoc]
          _ = e * q := by rw [hqp]
          _ = e := heq
  exact haux _ p rfl hp hp0

private theorem exists_orthogonal_minProjs :
    ∀ d : ℕ, ∀ p : B.Alg,
      Module.finrank ℂ (LinearMap.range (Algebra.lmul ℂ B.Alg p)) = d →
      IsProjection p →
      ∃ (n : ℕ) (e : Fin n → B.Alg),
        (∀ i, B.IsMinProj (e i)) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        ∑ i : Fin n, e i = p := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hdim hp
    by_cases hp0 : p = 0
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hp0]⟩
    · rcases B.exists_isMinProj_le hp hp0 with ⟨e0, he0_min, he0p⟩
      have hpe0 : p * e0 = e0 := by
        have h := congrArg star he0p
        simpa [star_mul, hp.2.star_eq, he0_min.1.2.star_eq] using h
      let p' : B.Alg := p - e0
      have hp' : IsProjection p' := by
        refine ⟨?_, ?_⟩
        · calc
            (p - e0) * (p - e0) = p * p - p * e0 - e0 * p + e0 * e0 := by noncomm_ring
            _ = p - e0 - e0 + e0 := by rw [hp.1, hpe0, he0p, he0_min.1.1]
            _ = p - e0 := by abel
        · change star (p - e0) = p - e0
          rw [star_sub, hp.2.star_eq, he0_min.1.2.star_eq]
      have hpp' : p * p' = p' := by
        simp only [p', mul_sub, hp.1, hpe0]
      have he0p' : e0 * p' = 0 := by
        simp only [p', mul_sub, he0p, he0_min.1.1, sub_self]
      have hp'e0 : p' * e0 = 0 := by
        simp only [p', sub_mul, hpe0, he0_min.1.1, sub_self]
      have hle : LinearMap.range (Algebra.lmul ℂ B.Alg p') ≤
          LinearMap.range (Algebra.lmul ℂ B.Alg p) := by
        rintro _ ⟨x, rfl⟩
        exact ⟨p' * x, by change p * (p' * x) = p' * x; rw [← mul_assoc, hpp']⟩
      have hlt : LinearMap.range (Algebra.lmul ℂ B.Alg p') <
          LinearMap.range (Algebra.lmul ℂ B.Alg p) := by
        refine lt_of_le_of_ne hle fun heq ↦ he0_min.2.1 ?_
        have he0_mem : e0 ∈ LinearMap.range (Algebra.lmul ℂ B.Alg p) :=
          ⟨e0, by change p * e0 = e0; exact hpe0⟩
        rw [← heq] at he0_mem
        rcases he0_mem with ⟨y, hy⟩
        change p' * y = e0 at hy
        calc
          e0 = e0 * e0 := he0_min.1.1.symm
          _ = e0 * (p' * y) := by rw [hy]
          _ = (e0 * p') * y := by rw [← mul_assoc]
          _ = 0 := by rw [he0p', zero_mul]
      have hdim_lt : Module.finrank ℂ (LinearMap.range (Algebra.lmul ℂ B.Alg p')) < d := by
        rw [← hdim]
        exact Submodule.finrank_lt_finrank_of_lt hlt
      rcases ih _ hdim_lt p' rfl hp' with ⟨m, e, he_min, he_orth, he_sum⟩
      have hp'ei : ∀ i : Fin m, p' * e i = e i := by
        intro i
        rw [← he_sum, Finset.sum_mul, Finset.sum_eq_single i]
        · exact (he_min i).1.1
        · intro j _ hji; exact he_orth j i hji
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      have heip' : ∀ i : Fin m, e i * p' = e i := by
        intro i
        rw [← he_sum, Finset.mul_sum, Finset.sum_eq_single i]
        · exact (he_min i).1.1
        · intro j _ hji; exact he_orth i j (Ne.symm hji)
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      refine ⟨m + 1, Fin.cons e0 e, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases he0_min he_min i
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
          calc
            e0 * e j' = e0 * (p' * e j') := by rw [hp'ei j']
            _ = (e0 * p') * e j' := by rw [← mul_assoc]
            _ = 0 := by rw [he0p', zero_mul]
        · refine Fin.cases (fun _ ↦ ?_) (fun j' h ↦ ?_) j
          · calc
              e i' * e0 = (e i' * p') * e0 := by rw [heip' i']
              _ = e i' * (p' * e0) := by rw [mul_assoc]
              _ = 0 := by rw [hp'e0, mul_zero]
          · exact he_orth i' j' (fun h' ↦ h (congrArg Fin.succ h'))
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, he_sum, p', add_sub_cancel]

/-- Every `BoundedSystem` unconditionally admits a complete finite system of matrix units
`E : Fin n → Fin n → B.Alg` (`n ≥ 1`) spanning `B.Alg`. -/
theorem exists_matrixUnits :
    ∃ (n : ℕ) (_ : 0 < n) (E : Fin n → Fin n → B.Alg),
      (∀ i j, star (E i j) = E j i) ∧
      (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧
      (∑ i : Fin n, E i i = 1) ∧
      (∀ i j, E i j ≠ 0) ∧
      (∀ x : B.Alg, ∃ c : Fin n → Fin n → ℂ, x = ∑ i, ∑ j, c i j • E i j) := by
  have hone_proj : IsProjection (1 : B.Alg) := ⟨mul_one 1, star_one _⟩
  rcases B.exists_orthogonal_minProjs _ 1 rfl hone_proj with ⟨n, e, he_min, he_orth, he_sum⟩
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at he_sum
  let i0 : Fin n := ⟨0, hn⟩
  have hconnect : ∀ i j : Fin n, ∃ x : B.Alg, e i * x * e j ≠ 0 := by
    intro i j
    by_contra hnone
    push Not at hnone
    let P : Fin n → Prop := fun k ↦ ∃ x : B.Alg, e k * x * e j ≠ 0
    let decP : DecidablePred P := Classical.decPred P
    let z : B.Alg := ∑ k : Fin n, @ite _ (P k) (decP k) (e k) 0
    have hz_left : ∀ a : Fin n, e a * z = @ite _ (P a) (decP a) (e a) 0 := by
      intro a
      dsimp only [z]
      rw [Finset.mul_sum, Finset.sum_eq_single a]
      · split_ifs
        · exact (he_min a).1.1
        · rw [mul_zero]
      · intro k _ hka
        split_ifs
        · exact he_orth a k (Ne.symm hka)
        · rw [mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    have hz_right : ∀ b : Fin n, z * e b = @ite _ (P b) (decP b) (e b) 0 := by
      intro b
      dsimp only [z]
      rw [Finset.sum_mul, Finset.sum_eq_single b]
      · split_ifs
        · exact (he_min b).1.1
        · rw [zero_mul]
      · intro k _ hkb
        split_ifs
        · exact he_orth k b hkb
        · rw [zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ b) hmem
    have hstar_mul_ne : ∀ w : B.Alg, w ≠ 0 → star w * w ≠ 0 := by
      intro w hw h0
      have hn2 : ‖w‖ * ‖w‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
      exact hw (norm_eq_zero.mp (mul_self_eq_zero.mp hn2))
    have hP_iff : ∀ a b : Fin n, ∀ y : B.Alg, e a * y * e b ≠ 0 → (P a ↔ P b) := by
      intro a b y huy
      let u : B.Alg := e a * y * e b
      constructor
      · rintro ⟨x, hx⟩
        let v : B.Alg := e a * x * e j
        have hu_star : u * star u = e a * (y * e b * star y) * e a := by
          simp only [u, star_mul, (he_min a).1.2.star_eq, (he_min b).1.2.star_eq, mul_assoc]
          rw [← mul_assoc (e b) (e b), (he_min b).1.1]
        rcases B.corner_eq_smul_of_isMinProj (he_min a) (y * e b * star y) with ⟨c, hc⟩
        have huc : u * star u = c • e a := hu_star.trans hc
        have hc0 : c ≠ 0 := by
          intro h0
          have hsu0 : star (star u) * star u = 0 := by
            rw [star_star, huc, h0, zero_smul]
          exact hstar_mul_ne (star u) (fun h ↦ huy (by simpa using congrArg star h)) hsu0
        have huv : star u * v ≠ 0 := by
          intro h0
          have h1 : (u * star u) * v = 0 := by rw [mul_assoc, h0, mul_zero]
          have h2 : (u * star u) * v = c • v := by
            rw [huc, smul_mul_assoc]
            congr 1
            simp only [v, ← mul_assoc, (he_min a).1.1]
          rw [h2] at h1
          exact hx ((smul_eq_zero.mp h1).resolve_left hc0)
        refine ⟨star y * e a * x, ?_⟩
        have heq : e b * (star y * e a * x) * e j = star u * v := by
          simp only [u, v, star_mul, (he_min a).1.2.star_eq, (he_min b).1.2.star_eq, mul_assoc]
          rw [← mul_assoc (e a) (e a), (he_min a).1.1]
        rw [heq]
        exact huv
      · rintro ⟨x, hx⟩
        let v : B.Alg := e b * x * e j
        have hsu : star u * u = e b * (star y * e a * y) * e b := by
          simp only [u, star_mul, (he_min a).1.2.star_eq, (he_min b).1.2.star_eq, mul_assoc]
          rw [← mul_assoc (e a) (e a), (he_min a).1.1]
        rcases B.corner_eq_smul_of_isMinProj (he_min b) (star y * e a * y) with ⟨c, hc⟩
        have huc : star u * u = c • e b := hsu.trans hc
        have hc0 : c ≠ 0 := by
          intro h0
          exact hstar_mul_ne u huy (by rw [huc, h0, zero_smul])
        have huv : u * v ≠ 0 := by
          intro h0
          have h1 : (star u * u) * v = 0 := by rw [mul_assoc, h0, mul_zero]
          have h2 : (star u * u) * v = c • v := by
            rw [huc, smul_mul_assoc]
            congr 1
            simp only [v, ← mul_assoc, (he_min b).1.1]
          rw [h2] at h1
          exact hx ((smul_eq_zero.mp h1).resolve_left hc0)
        refine ⟨y * e b * x, ?_⟩
        have heq : e a * (y * e b * x) * e j = u * v := by
          simp only [u, v, mul_assoc]
          rw [← mul_assoc (e b) (e b), (he_min b).1.1]
        rw [heq]
        exact huv
    have hz_cent : ∀ y : B.Alg, Commute z y := by
      intro y
      change z * y = y * z
      have hy_exp : ∀ w : B.Alg, w = ∑ a : Fin n, ∑ b : Fin n, e a * w * e b := by
        intro w
        calc
          w = 1 * w * 1 := by rw [one_mul, mul_one]
          _ = (∑ a : Fin n, e a) * w * (∑ b : Fin n, e b) := by rw [he_sum]
          _ = ∑ a : Fin n, ∑ b : Fin n, e a * w * e b := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
      rw [hy_exp (z * y), hy_exp (y * z)]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hL : e a * (z * y) * e b = (e a * z) * y * e b := by simp only [mul_assoc]
      have hR : e a * (y * z) * e b = e a * y * (z * e b) := by simp only [mul_assoc]
      rw [hL, hR, hz_left a, hz_right b]
      by_cases huy : e a * y * e b = 0
      · split_ifs <;> simp [huy]
      · have hiff := hP_iff a b y huy
        split_ifs with hpa hpb hpb
        · rfl
        · exact absurd (hiff.mp hpa) hpb
        · exact absurd (hiff.mpr hpb) hpa
        · simp
    rcases B.trivial_center z hz_cent with ⟨c, hc⟩
    have hPj : P j := ⟨1, by rw [mul_one, (he_min j).1.1]; exact (he_min j).2.1⟩
    have hPi : ¬ P i := fun ⟨x, hx⟩ ↦ hx (hnone x)
    have hzj : e j = c • e j := by
      have h := hz_right j
      split_ifs at h
      rw [hc, smul_mul_assoc, one_mul] at h
      exact h.symm
    have hc1 : c = 1 := by
      have h0 : (c - 1) • e j = 0 := by rw [sub_smul, one_smul, ← hzj, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (he_min j).2.1)
    have hzi : (0 : B.Alg) = e i := by
      have h := hz_right i
      split_ifs at h
      rw [hc, hc1, one_smul, one_mul] at h
      exact h.symm
    exact (he_min i).2.1 hzi.symm
  have hu_ex : ∀ i : Fin n, ∃ u : B.Alg,
      u * star u = e i0 ∧ star u * u = e i ∧ e i0 * u = u ∧ u * e i = u := by
    intro i
    rcases hconnect i0 i with ⟨x, hx⟩
    let w : B.Alg := e i0 * x * e i
    have hw_ne : w ≠ 0 := hx
    have hsw_corner : star w * w = e i * (star x * e i0 * x) * e i := by
      simp only [w, star_mul, (he_min i0).1.2.star_eq, (he_min i).1.2.star_eq, mul_assoc]
      rw [← mul_assoc (e i0) (e i0), (he_min i0).1.1]
    rcases B.corner_eq_smul_of_isMinProj (he_min i) (star x * e i0 * x) with ⟨c, hc⟩
    have hsw : star w * w = c • e i := hsw_corner.trans hc
    have htr_pos : ∀ y : B.Alg, y ≠ 0 →
        0 < (B.tracial (star y * y)).re ∧ (B.tracial (star y * y)).im = 0 := by
      intro y hy
      have hnn : (0 : ℂ) ≤ B.tracial (star y * y) := B.tracial.map_nonneg (star_mul_self_nonneg y)
      have hre_nn : 0 ≤ (B.tracial (star y * y)).re := (Complex.le_def.mp hnn).1
      have him0 : (B.tracial (star y * y)).im = 0 := (Complex.le_def.mp hnn).2.symm
      have hne0 : B.tracial (star y * y) ≠ 0 := fun h0 ↦ hy (B.tracial_faithful y h0)
      have hre_ne : (B.tracial (star y * y)).re ≠ 0 := by
        intro hr0
        exact hne0 (Complex.ext hr0 him0)
      exact ⟨lt_of_le_of_ne hre_nn (Ne.symm hre_ne), him0⟩
    have htr_w := htr_pos w hw_ne
    have hei_sq : star (e i) * e i = e i := by rw [(he_min i).1.2.star_eq, (he_min i).1.1]
    have htr_e : 0 < (B.tracial (e i)).re ∧ (B.tracial (e i)).im = 0 := by
      simpa [hei_sq] using htr_pos (e i) (he_min i).2.1
    have htr_eq : B.tracial (star w * w) = c * B.tracial (e i) := by
      rw [hsw, map_smul, smul_eq_mul]
    have htw_real : B.tracial (star w * w) = ((B.tracial (star w * w)).re : ℂ) :=
      Complex.ext rfl htr_w.2
    have hte_real : B.tracial (e i) = ((B.tracial (e i)).re : ℂ) :=
      Complex.ext rfl htr_e.2
    let r : ℝ := (B.tracial (star w * w)).re / (B.tracial (e i)).re
    have hr_pos : 0 < r := div_pos htr_w.1 htr_e.1
    have hc_eq : c = (r : ℂ) := by
      have hte_ne : ((B.tracial (e i)).re : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt htr_e.1)
      rw [htw_real, hte_real] at htr_eq
      dsimp only [r]
      rw [Complex.ofReal_div, eq_div_iff hte_ne]
      exact htr_eq.symm
    let u : B.Alg := (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • w
    have hsuu : star u * u = e i := by
      dsimp only [u]
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr_pos.le,
        hsw, hc_eq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hr_pos),
        Complex.ofReal_one, one_smul]
    have he0u : e i0 * u = u := by
      dsimp only [u, w]
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, (he_min i0).1.1]
    have huei : u * e i = u := by
      dsimp only [u, w]
      rw [smul_mul_assoc, mul_assoc, (he_min i).1.1]
    have husu_corner : u * star u = e i0 * (u * star u) * e i0 := by
      have hsu0 : star u * e i0 = star u := by
        have h := congrArg star he0u
        simpa [star_mul, (he_min i0).1.2.star_eq] using h
      rw [← mul_assoc, he0u, mul_assoc, hsu0]
    rcases B.corner_eq_smul_of_isMinProj (he_min i0) (u * star u) with ⟨d, hd⟩
    have husu_d : u * star u = d • e i0 := husu_corner.trans hd
    have husu_sq : (u * star u) * (u * star u) = u * star u := by
      calc
        (u * star u) * (u * star u) = u * (star u * u) * star u := by simp only [mul_assoc]
        _ = (u * e i) * star u := by rw [hsuu]
        _ = u * star u := by rw [huei]
    have hd_sq : d * d = d := by
      have h : (d * d - d) • e i0 = 0 := by
        rw [sub_smul]
        have h1 : (d • e i0) * (d • e i0) = (d * d) • e i0 := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, (he_min i0).1.1]
        rw [← h1, ← husu_d, husu_sq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right (he_min i0).2.1)
    have husu_ne : u * star u ≠ 0 := by
      intro h0
      have h1 : e i = 0 := by
        calc
          e i = e i * e i := (he_min i).1.1.symm
          _ = (star u * u) * (star u * u) := by rw [hsuu]
          _ = star u * (u * star u) * u := by simp only [mul_assoc]
          _ = 0 := by rw [h0, mul_zero, zero_mul]
      exact (he_min i).2.1 h1
    have hd1 : d = 1 := by
      have hd0 : d ≠ 0 := fun h0 ↦ husu_ne (by rw [husu_d, h0, zero_smul])
      have hfac : d * (d - 1) = 0 := by linear_combination hd_sq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hd0)
    exact ⟨u, by rw [husu_d, hd1, one_smul], hsuu, he0u, huei⟩
  choose u hu_l hu_r hu_e0 hu_ei using hu_ex
  let E : Fin n → Fin n → B.Alg := fun i j ↦ star (u i) * u j
  have hstar_E : ∀ i j, star (E i j) = E j i := by
    intro i j
    dsimp only [E]
    rw [star_mul, star_star]
  have hmul_E : ∀ i j k l, E i j * E k l = if j = k then E i l else 0 := by
    intro i j k l
    dsimp only [E]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl]
      calc
        star (u i) * u j * (star (u j) * u l)
          = star (u i) * (u j * star (u j)) * u l := by simp only [mul_assoc]
        _ = star (u i) * (e i0 * u l) := by rw [hu_l j, mul_assoc]
        _ = star (u i) * u l := by rw [hu_e0 l]
    · rw [ite_eq_right hjk]
      have hsu : star (u k) = e k * star (u k) := by
        have h := congrArg star (hu_ei k)
        simpa [star_mul, (he_min k).1.2.star_eq] using h.symm
      calc
        star (u i) * u j * (star (u k) * u l)
          = star (u i) * (u j * e j) * (e k * star (u k)) * u l := by
            rw [hu_ei j, ← hsu]; simp only [mul_assoc]
        _ = star (u i) * u j * (e j * e k) * (star (u k) * u l) := by simp only [mul_assoc]
        _ = 0 := by rw [he_orth j k hjk, mul_zero, zero_mul]
  have hsum_E : ∑ i : Fin n, E i i = 1 := by
    have hdiag : ∀ i : Fin n, E i i = e i := fun i ↦ hu_r i
    simp only [hdiag, he_sum]
  have hne_E : ∀ i j, E i j ≠ 0 := by
    intro i j h0
    have h1 : e i = 0 := by
      calc
        e i = E i i := (hu_r i).symm
        _ = E i j * E j i := by rw [hmul_E, ite_eq_left rfl]
        _ = 0 := by rw [h0, zero_mul]
    exact (he_min i).2.1 h1
  have hspan_E : ∀ x : B.Alg, ∃ c : Fin n → Fin n → ℂ, x = ∑ i, ∑ j, c i j • E i j := by
    intro x
    have hcoeff : ∀ i j : Fin n, ∃ c : ℂ, e i * x * e j = c • E i j := by
      intro i j
      have hcor : u i * (e i * x * e j) * star (u j) = e i0 * (u i * x * star (u j)) * e i0 := by
        have hsu0 : star (u j) * e i0 = star (u j) := by
          have h := congrArg star (hu_e0 j)
          simpa [star_mul, (he_min i0).1.2.star_eq] using h
        have h1 : u i * e i = u i := hu_ei i
        have h2 : e j * star (u j) = star (u j) := by
          have h := congrArg star (hu_ei j)
          simpa [star_mul, (he_min j).1.2.star_eq] using h
        calc
          u i * (e i * x * e j) * star (u j)
            = (u i * e i) * x * (e j * star (u j)) := by simp only [mul_assoc]
          _ = (e i0 * u i) * x * (star (u j) * e i0) := by rw [h1, h2, hu_e0 i, hsu0]
          _ = e i0 * (u i * x * star (u j)) * e i0 := by simp only [mul_assoc]
      rcases B.corner_eq_smul_of_isMinProj (he_min i0) (u i * x * star (u j)) with ⟨c, hc⟩
      have heq := hcor.trans hc
      refine ⟨c, ?_⟩
      calc
        e i * x * e j = (star (u i) * u i) * (e i * x * e j) * (star (u j) * u j) := by
          rw [hu_r i, hu_r j]
          simp only [mul_assoc]
          rw [(he_min j).1.1, ← mul_assoc (e i) (e i), (he_min i).1.1, ← mul_assoc]
        _ = star (u i) * (u i * (e i * x * e j) * star (u j)) * u j := by simp only [mul_assoc]
        _ = star (u i) * (c • e i0) * u j := by rw [heq]
        _ = c • (star (u i) * (e i0 * u j)) := by
          rw [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = c • E i j := by rw [hu_e0 j]
    choose c hc using hcoeff
    refine ⟨c, ?_⟩
    calc
      x = 1 * x * 1 := by rw [one_mul, mul_one]
      _ = (∑ i : Fin n, e i) * x * (∑ j : Fin n, e j) := by rw [he_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, e i * x * e j := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, c i j • E i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hc i j
  exact ⟨n, hn, E, hstar_E, hmul_E, hsum_E, hne_E, hspan_E⟩

/-- Every `BoundedSystem` algebra `B.Alg` is a simple ring, admitting no nontrivial two-sided ideals
and therefore no proper quotient algebras. -/
theorem isSimpleRing_alg : IsSimpleRing B.Alg := by
  rcases B.exists_matrixUnits with ⟨n, _, E, _, hmul, hsum, hne, hspan⟩
  have hbot_ne_top : (⊥ : TwoSidedIdeal B.Alg) ≠ ⊤ := bot_ne_top
  have heq : ∀ I : TwoSidedIdeal B.Alg, I = ⊥ ∨ I = ⊤ := by
    intro I
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have hex : ∃ x ∈ I, x ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hI
        refine le_antisymm (fun x hx ↦ ?_) bot_le
        rw [hno x hx]
        exact (⊥ : TwoSidedIdeal B.Alg).zero_mem
      rcases hex with ⟨x, hxI, hx0⟩
      rcases hspan x with ⟨c, hcx⟩
      have hex_c : ∃ i0 j0 : Fin n, c i0 j0 ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hx0
        rw [hcx]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hno i j, zero_smul]
      rcases hex_c with ⟨i0, j0, hc0⟩
      have hcorner : E i0 i0 * x * E j0 j0 = c i0 j0 • E i0 j0 := by
        rw [hcx, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i0]
        · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j0]
          · rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_left rfl, hmul, ite_eq_left rfl]
          · intro j _ hne_j
            rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_left rfl, hmul,
              ite_eq_right hne_j, smul_zero]
          · intro hmem; exact absurd (Finset.mem_univ j0) hmem
        · intro i _ hne_i
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_right (Ne.symm hne_i), zero_mul,
            smul_zero]
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
      have hE_mem : E i0 j0 ∈ I := by
        have h1 : c i0 j0 • E i0 j0 ∈ I := by
          rw [← hcorner]
          exact I.mul_mem_right (E i0 i0 * x) (E j0 j0) (I.mul_mem_left (E i0 i0) x hxI)
        have h2 : ((c i0 j0)⁻¹ • (1 : B.Alg)) * (c i0 j0 • E i0 j0) ∈ I :=
          I.mul_mem_left _ _ h1
        simpa [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc0,
          mul_inv_cancel₀ hc0] using h2
      have hdiag_mem : ∀ k : Fin n, E k k ∈ I := by
        intro k
        have h1 : E k i0 * E i0 j0 * E j0 k = E k k := by
          rw [hmul, ite_eq_left rfl, hmul, ite_eq_left rfl]
        rw [← h1]
        exact I.mul_mem_right (E k i0 * E i0 j0) (E j0 k)
          (I.mul_mem_left (E k i0) (E i0 j0) hE_mem)
      have hsum_mem : ∀ s : Finset (Fin n), ∑ k ∈ s, E k k ∈ I := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          exact I.zero_mem
        | insert k s hks ih =>
          rw [Finset.sum_insert hks]
          exact I.add_mem (hdiag_mem k) ih
      have h1_mem : (1 : B.Alg) ∈ I := by
        rw [← hsum]
        exact hsum_mem Finset.univ
      refine le_antisymm le_top fun y _ ↦ ?_
      simpa using I.mul_mem_left y 1 h1_mem
  exact ⟨{ exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩, eq_bot_or_eq_top := heq }⟩

instance instIsSimpleRingAlg : IsSimpleRing B.Alg := B.isSimpleRing_alg

/-- Every complex-linear, normalized, tracial functional `φ : B.Alg → ℂ` coincides with `B.tracial`
at arbitrary causal depth. -/
theorem tracial_unique (φ : B.Alg → ℂ)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hsmul : ∀ (c : ℂ) a, φ (c • a) = c * φ a)
    (h1 : φ 1 = 1)
    (htr : ∀ a b, φ (a * b) = φ (b * a)) (a : B.Alg) :
    φ a = B.tracial a := by
  rcases B.exists_matrixUnits with ⟨n, hn, E, _, hmul, hsum, _, hspan⟩
  have hval : ∀ (ψ : B.Alg → ℂ),
      (∀ x y, ψ (x + y) = ψ x + ψ y) →
      (∀ (c : ℂ) x, ψ (c • x) = c * ψ x) →
      ψ 1 = 1 →
      (∀ x y, ψ (x * y) = ψ (y * x)) →
      ∀ i j : Fin n, ψ (E i j) = if i = j then (n : ℂ)⁻¹ else 0 := by
    intro ψ hψ_add hψ_smul hψ1 hψ_tr i j
    have hψ0 : ψ 0 = 0 := by
      have h := hψ_smul 0 0
      simpa using h
    have hψ_sum : ∀ (s : Finset (Fin n)) (g : Fin n → B.Alg),
        ψ (∑ k ∈ s, g k) = ∑ k ∈ s, ψ (g k) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [hψ0]
      | insert k s hks ih => rw [Finset.sum_insert hks, Finset.sum_insert hks, hψ_add, ih]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hdiag_eq : ∀ k : Fin n, ψ (E k k) = ψ (E i i) := by
        intro k
        have hL : E k i * E i k = E k k := by rw [hmul, ite_eq_left rfl]
        have hR : E i k * E k i = E i i := by rw [hmul, ite_eq_left rfl]
        rw [← hL, hψ_tr, hR]
      have hsum_val : (n : ℂ) * ψ (E i i) = 1 := by
        have h := congrArg ψ hsum
        rw [hψ1, hψ_sum] at h
        have hc : ∑ k : Fin n, ψ (E k k) = (n : ℂ) * ψ (E i i) := by
          rw [Finset.sum_congr rfl fun k _ ↦ hdiag_eq k, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hc] at h
        exact h
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      calc
        ψ (E i i) = (n : ℂ)⁻¹ * ((n : ℂ) * ψ (E i i)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
        _ = (n : ℂ)⁻¹ := by rw [hsum_val, mul_one]
    · rw [ite_eq_right hij]
      have hL : E i i * E i j = E i j := by rw [hmul, ite_eq_left rfl]
      have hR : E i j * E i i = 0 := by rw [hmul, ite_eq_right (Ne.symm hij)]
      rw [← hL, hψ_tr, hR, hψ0]
  have hφ_E := hval φ hadd hsmul h1 htr
  have htr_E := hval (fun x ↦ B.tracial x) (fun x y ↦ map_add B.tracial x y)
    (fun c x ↦ by rw [map_smul, smul_eq_mul]) B.tracial_one B.tracial_mul_comm
  have hφ_sum : ∀ (s : Finset (Fin n)) (g : Fin n → B.Alg),
      φ (∑ k ∈ s, g k) = ∑ k ∈ s, φ (g k) := by
    intro s g
    have hφ0 : φ 0 = 0 := by simpa using hsmul 0 0
    induction s using Finset.induction_on with
    | empty => simp [hφ0]
    | insert k s hks ih => rw [Finset.sum_insert hks, Finset.sum_insert hks, hadd, ih]
  rcases hspan a with ⟨c, hca⟩
  rw [hca, hφ_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hφ_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul, map_smul, smul_eq_mul, hφ_E i j, htr_E i j]

/-- Every unital `ℂ`-algebra endomorphism of `B.Alg` automatically preserves `B.tracial`. -/
theorem tracial_end_inv (Φ : B.Alg → B.Alg)
    (hadd : ∀ a b, Φ (a + b) = Φ a + Φ b)
    (hsmul : ∀ (c : ℂ) a, Φ (c • a) = c • Φ a)
    (hmul : ∀ a b, Φ (a * b) = Φ a * Φ b)
    (h1 : Φ 1 = 1) (a : B.Alg) :
    B.tracial (Φ a) = B.tracial a :=
  B.tracial_unique (fun x ↦ B.tracial (Φ x))
    (fun x y ↦ by rw [hadd, map_add])
    (fun c x ↦ by rw [hsmul, map_smul, smul_eq_mul])
    (by rw [h1, B.tracial_one])
    (fun x y ↦ by rw [hmul, hmul, B.tracial_mul_comm]) a

/-- Every `BoundedSystem` has perfect-square complex algebra dimension `n ^ 2` (`n ≥ 1`). -/
theorem exists_finrank_eq_sq :
    ∃ n : ℕ, 0 < n ∧ Module.finrank ℂ B.Alg = n ^ 2 := by
  rcases B.exists_matrixUnits with ⟨n, hn, E, _, hmul, _, hne, hspan⟩
  let v : Fin n × Fin n → B.Alg := fun p ↦ E p.1 p.2
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p0
    have h0 : E p0.1 p0.1 * (∑ p : Fin n × Fin n, g p • v p) * E p0.2 p0.2 = 0 := by
      rw [hg, mul_zero, zero_mul]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single p0] at h0
    · dsimp only [v] at h0
      rw [mul_smul_comm, smul_mul_assoc, hmul, ite_eq_left rfl, hmul, ite_eq_left rfl] at h0
      exact (smul_eq_zero.mp h0).resolve_right (hne p0.1 p0.2)
    · intro p _ hp
      dsimp only [v]
      rw [mul_smul_comm, smul_mul_assoc]
      by_cases h1 : p0.1 = p.1
      · have h2 : p.2 ≠ p0.2 := fun h2 ↦ hp (Prod.ext h1.symm h2)
        rw [hmul, ite_eq_left h1, hmul, ite_eq_right h2, smul_zero]
      · rw [hmul, ite_eq_right h1, zero_mul, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ p0) hmem
  have hsp : (⊤ : Submodule ℂ B.Alg) ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    rcases hspan x with ⟨c, hcx⟩
    rw [hcx]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  let b : Module.Basis (Fin n × Fin n) ℂ B.Alg := Module.Basis.mk hli hsp
  refine ⟨n, hn, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, sq]

end BoundedSystem
