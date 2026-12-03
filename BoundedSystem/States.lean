module

public import BoundedSystem.GNS
public import BoundedSystem.Projections
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
This module develops C⋆-algebraic state theory, `k`-ary Cuntz hierarchies, splitting-indexed KMS
states, and the no-go theorems showing that absolute `2⁻ᵏ` weights are splitting-gauge artifacts:

- Continuity of positive linear functionals `ω : A →ₚ[ℂ] ℂ`, their closed `*-subalgebra`
  centralizer `stateCentralizer ω`, and positive square roots inside `stateCentralizer ω`.
- `k`-ary refinement isometries `kAryIsom k t m i`, projections `kAryProj k t m i`, closed UHF
  `k^∞` core `kAryCore k t`, `β = log k` KMS identities, `kAryCore k t ≤ stateCentralizer ω`,
  non-traciality (`k ≥ 2`), and `k^m ≤ rank(ω.GNS)`.
- Upper-triangular `k`-fold splittings `IsDirKSplitting D k t`, local refinement `refineTuple`, and
  order-preserving inner automorphisms between splittings of equal size.
- Unique splitting-indexed Klein-4-invariant vacuum state `B.splittingVacuum hs` constructed via
  `uniqueChoose` from `existsUnique_kFoldCoarseMap_state`.
- No-go and gauge-shift theorems: no normalized state is simultaneously `2`-fold and `k`-fold
  equal-weight invariant (`k ≥ 3`), and an explicit `Dir`-, `flipAut`-, and `signAut`-preserving
  inner automorphism shifts `B.splittingVacuum hs` from `1/16` to `1/4` on a dyadic projection.
-/

@[expose] public section

open scoped ComplexOrder Topology InnerProductSpace
open Filter

universe u

/-- For any `ℂ`-linear functional `f` on a `StarOrderedRing` `A`, nonnegativity on elements of the
form `star s * s` suffices for monotonicity. -/
theorem monotone_of_nonneg_star_mul_self {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Module ℂ A] (f : A →ₗ[ℂ] ℂ)
    (hpos : ∀ s : A, (0 : ℂ) ≤ f (star s * s)) : Monotone f := by
  intro x y hxy
  rw [StarOrderedRing.le_iff] at hxy
  rcases hxy with ⟨p, hp, rfl⟩
  rw [map_add]
  refine le_add_of_nonneg_right ?_
  induction hp using AddSubmonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨s, rfl⟩
    exact hpos s
  | zero =>
    rw [map_zero]
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact add_nonneg ihu ihv

section GeneralCStar

variable {A : Type*} [CStarAlgebra A]

/-- Inner `*-algebra` automorphism `x ↦ U * x * star U` induced by a two-sided unitary `U`. -/
def innerStarAlgEquiv {U : A} (hL : star U * U = 1) (hR : U * star U = 1) : A ≃⋆ₐ[ℂ] A where
  toFun x := U * x * star U
  invFun x := star U * x * U
  left_inv x := by
    calc
      star U * (U * x * star U) * U = (star U * U) * x * (star U * U) := by simp only [mul_assoc]
      _ = x := by rw [hL, one_mul, mul_one]
  right_inv x := by
    calc
      U * (star U * x * U) * star U = (U * star U) * x * (U * star U) := by simp only [mul_assoc]
      _ = x := by rw [hR, one_mul, mul_one]
  map_mul' x y := by
    calc
      U * (x * y) * star U = U * x * (star U * U) * y * star U := by
        rw [hL, mul_one]; simp only [mul_assoc]
      _ = (U * x * star U) * (U * y * star U) := by simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by simp
  map_star' x := by rw [star_mul, star_mul, star_star, ← mul_assoc]

@[simp]
theorem innerStarAlgEquiv_apply {U : A} (hL : star U * U = 1) (hR : U * star U = 1) (x : A) :
    innerStarAlgEquiv hL hR x = U * x * star U :=
  rfl

/-- `k`-ary refinement isometries `kAryIsom k t m i` (`i < k ^ m`) in big-endian lexicographic
order for a Cuntz `k`-tuple `t`. -/
def kAryIsom (k : ℕ) (t : ℕ → A) : ℕ → ℕ → A
  | 0, _ => 1
  | m + 1, i => t (i / k ^ m) * kAryIsom k t m (i % k ^ m)

/-- `k`-ary refinement projection `kAryProj k t m i = V_{m,i} * V_{m,i}*` at scale `m`. -/
def kAryProj (k : ℕ) (t : ℕ → A) (m i : ℕ) : A :=
  kAryIsom k t m i * star (kAryIsom k t m i)

@[simp]
theorem kAryIsom_zero (k : ℕ) (t : ℕ → A) (i : ℕ) : kAryIsom k t 0 i = 1 :=
  rfl

@[simp]
theorem kAryIsom_one (k : ℕ) (t : ℕ → A) (i : ℕ) : kAryIsom k t 1 i = t i := by
  simp [kAryIsom]

theorem kAryIsom_step (k : ℕ) (t : ℕ → A) (m d r : ℕ) (hk : 0 < k) (hr : r < k ^ m) :
    kAryIsom k t (m + 1) (d * k ^ m + r) = t d * kAryIsom k t m r := by
  have hpow : 0 < k ^ m := pow_pos hk m
  change t ((d * k ^ m + r) / k ^ m) * kAryIsom k t m ((d * k ^ m + r) % k ^ m) =
    t d * kAryIsom k t m r
  rw [mul_comm d (k ^ m), Nat.mul_add_div hpow, Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]

theorem kAryIsom_mul_right {k : ℕ} (hk : 0 < k) (t : ℕ → A) (m i d : ℕ)
    (hi : i < k ^ m) (hd : d < k) :
    kAryIsom k t (m + 1) (i * k + d) = kAryIsom k t m i * t d := by
  induction m generalizing i with
  | zero =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp [kAryIsom]
  | succ m ih =>
    have hpow : 0 < k ^ m := pow_pos hk m
    have hpow1 : k ^ (m + 1) = k ^ m * k := pow_succ k m
    have hdiv : (i * k + d) / k ^ (m + 1) = i / k ^ m := by
      rw [hpow1, mul_comm (k ^ m) k, ← Nat.div_div_eq_div_mul, mul_comm i k,
        Nat.mul_add_div hk, Nat.div_eq_of_lt hd, add_zero]
    have hmod : (i * k + d) % k ^ (m + 1) = (i % k ^ m) * k + d := by
      have h1 : i * k + d = k ^ (m + 1) * (i / k ^ m) + ((i % k ^ m) * k + d) := by
        have hdm := Nat.div_add_mod i (k ^ m)
        rw [hpow1]
        calc
          i * k + d = (k ^ m * (i / k ^ m) + i % k ^ m) * k + d := by rw [hdm]
          _ = (k ^ m * k) * (i / k ^ m) + ((i % k ^ m) * k + d) := by ring
      have hlt : (i % k ^ m) * k + d < k ^ (m + 1) := by
        rw [hpow1]
        have hrm : i % k ^ m < k ^ m := Nat.mod_lt i hpow
        have hle : i % k ^ m + 1 ≤ k ^ m := hrm
        calc
          (i % k ^ m) * k + d < (i % k ^ m) * k + k := Nat.add_lt_add_left hd _
          _ = (i % k ^ m + 1) * k := by ring
          _ ≤ k ^ m * k := Nat.mul_le_mul_right k hle
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    change t ((i * k + d) / k ^ (m + 1)) * kAryIsom k t (m + 1) ((i * k + d) % k ^ (m + 1)) =
      t (i / k ^ m) * kAryIsom k t m (i % k ^ m) * t d
    rw [hdiv, hmod, ih (i % k ^ m) (Nat.mod_lt i hpow), mul_assoc]

theorem kAryIsom_star_mul {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m i : ℕ) (hi : i < k ^ m) :
    star (kAryIsom k t m i) * kAryIsom k t m i = 1 := by
  induction m generalizing i with
  | zero => simp [kAryIsom]
  | succ m ih =>
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, zero_pow (Nat.succ_ne_zero m)] at hi
      omega
    have hpow : 0 < k ^ m := pow_pos hk m
    have hd : i / k ^ m < k := by
      rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
      exact hi
    have hr : i % k ^ m < k ^ m := Nat.mod_lt i hpow
    unfold kAryIsom
    rw [star_mul]
    calc
      star (kAryIsom k t m (i % k ^ m)) * star (t (i / k ^ m)) *
          (t (i / k ^ m) * kAryIsom k t m (i % k ^ m))
        = star (kAryIsom k t m (i % k ^ m)) * (star (t (i / k ^ m)) * t (i / k ^ m)) *
            kAryIsom k t m (i % k ^ m) := by simp only [mul_assoc]
      _ = star (kAryIsom k t m (i % k ^ m)) * kAryIsom k t m (i % k ^ m) := by
            rw [ht.1 _ hd, mul_one]
      _ = 1 := ih (i % k ^ m) hr

theorem kAryIsom_star_mul_of_ne {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m i j : ℕ)
    (hi : i < k ^ m) (hj : j < k ^ m) (hne : i ≠ j) :
    star (kAryIsom k t m i) * kAryIsom k t m j = 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero] at hi hj
    omega
  | succ m ih =>
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, zero_pow (Nat.succ_ne_zero m)] at hi
      omega
    have hpow : 0 < k ^ m := pow_pos hk m
    have hdi : i / k ^ m < k := by
      rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
      exact hi
    have hdj : j / k ^ m < k := by
      rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
      exact hj
    have hri : i % k ^ m < k ^ m := Nat.mod_lt i hpow
    have hrj : j % k ^ m < k ^ m := Nat.mod_lt j hpow
    unfold kAryIsom
    rw [star_mul]
    by_cases hdeq : i / k ^ m = j / k ^ m
    · have hrne : i % k ^ m ≠ j % k ^ m := by
        intro hreq
        apply hne
        rw [← Nat.div_add_mod i (k ^ m), ← Nat.div_add_mod j (k ^ m), hdeq, hreq]
      calc
        star (kAryIsom k t m (i % k ^ m)) * star (t (i / k ^ m)) *
            (t (j / k ^ m) * kAryIsom k t m (j % k ^ m))
          = star (kAryIsom k t m (i % k ^ m)) * (star (t (i / k ^ m)) * t (i / k ^ m)) *
              kAryIsom k t m (j % k ^ m) := by rw [hdeq]; simp only [mul_assoc]
        _ = star (kAryIsom k t m (i % k ^ m)) * kAryIsom k t m (j % k ^ m) := by
              rw [ht.1 _ hdi, mul_one]
        _ = 0 := ih (i % k ^ m) (j % k ^ m) hri hrj hrne
    · calc
        star (kAryIsom k t m (i % k ^ m)) * star (t (i / k ^ m)) *
            (t (j / k ^ m) * kAryIsom k t m (j % k ^ m))
          = star (kAryIsom k t m (i % k ^ m)) * (star (t (i / k ^ m)) * t (j / k ^ m)) *
              kAryIsom k t m (j % k ^ m) := by simp only [mul_assoc]
        _ = 0 := by rw [ht.2.1 _ hdi _ hdj hdeq, mul_zero, zero_mul]

theorem isProjection_kAryProj {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m i : ℕ)
    (hi : i < k ^ m) : IsProjection (kAryProj k t m i) := by
  refine ⟨?_, ?_⟩
  · calc
      kAryProj k t m i * kAryProj k t m i
        = kAryIsom k t m i * (star (kAryIsom k t m i) * kAryIsom k t m i) *
            star (kAryIsom k t m i) := by simp only [kAryProj, mul_assoc]
      _ = kAryProj k t m i := by rw [kAryIsom_star_mul ht m i hi, mul_one, kAryProj]
  · change star (kAryIsom k t m i * star (kAryIsom k t m i)) =
      kAryIsom k t m i * star (kAryIsom k t m i)
    rw [star_mul, star_star]

theorem kAryProj_mul_of_ne {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) {m i j : ℕ}
    (hi : i < k ^ m) (hj : j < k ^ m) (hne : i ≠ j) :
    kAryProj k t m i * kAryProj k t m j = 0 := by
  calc
    kAryProj k t m i * kAryProj k t m j
      = kAryIsom k t m i * (star (kAryIsom k t m i) * kAryIsom k t m j) *
          star (kAryIsom k t m j) := by simp only [kAryProj, mul_assoc]
    _ = 0 := by rw [kAryIsom_star_mul_of_ne ht m i j hi hj hne, mul_zero, zero_mul]

theorem kAryProj_sum {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    ∑ i ∈ Finset.range (k ^ m), kAryProj k t m i = 1 := by
  by_cases hnt : Nontrivial A
  · have hk : 0 < k := ht.one_le
    induction m with
    | zero => simp [kAryProj, kAryIsom]
    | succ m ih =>
      have hpow_pos : 0 < k ^ m := pow_pos hk m
      have hbij : ∑ i ∈ Finset.range (k ^ (m + 1)), kAryProj k t (m + 1) i =
          ∑ d ∈ Finset.range k, ∑ r ∈ Finset.range (k ^ m),
            kAryProj k t (m + 1) (d * k ^ m + r) := by
        rw [← Finset.sum_product']
        refine (Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * k ^ m + p.2) ?_ ?_ ?_ ?_).symm
        · rintro ⟨d, r⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hd, hr⟩
          have hd' := Finset.mem_range.mp hd
          have hr' := Finset.mem_range.mp hr
          refine Finset.mem_range.mpr ?_
          rw [pow_succ']
          have hle : d + 1 ≤ k := hd'
          calc
            d * k ^ m + r < d * k ^ m + k ^ m := Nat.add_lt_add_left hr' _
            _ = (d + 1) * k ^ m := by ring
            _ ≤ k * k ^ m := Nat.mul_le_mul_right _ hle
        · rintro ⟨d₁, r₁⟩ hp₁ ⟨d₂, r₂⟩ hp₂ heq
          have hr₁ := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
          have hr₂ := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
          have hdiv := congrArg (· / k ^ m) heq
          have hmod := congrArg (· % k ^ m) heq
          dsimp only at hdiv hmod
          rw [mul_comm d₁ (k ^ m), mul_comm d₂ (k ^ m),
            Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hr₁, add_zero,
            Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hr₂, add_zero] at hdiv
          rw [mul_comm d₁ (k ^ m), mul_comm d₂ (k ^ m),
            Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
          exact Prod.ext hdiv hmod
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          have hd : i / k ^ m < k := by
            rw [Nat.div_lt_iff_lt_mul hpow_pos, mul_comm, ← pow_succ]
            exact hi'
          have hr : i % k ^ m < k ^ m := Nat.mod_lt i hpow_pos
          exact ⟨⟨i / k ^ m, i % k ^ m⟩,
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd, Finset.mem_range.mpr hr⟩,
            by dsimp only; rw [mul_comm]; exact Nat.div_add_mod i (k ^ m)⟩
        · intro p _
          rfl
      rw [hbij]
      have hinner : ∀ d ∈ Finset.range k,
          ∑ r ∈ Finset.range (k ^ m), kAryProj k t (m + 1) (d * k ^ m + r) =
            t d * star (t d) := by
        intro d _
        calc
          ∑ r ∈ Finset.range (k ^ m), kAryProj k t (m + 1) (d * k ^ m + r)
            = ∑ r ∈ Finset.range (k ^ m), t d * kAryProj k t m r * star (t d) := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                rw [kAryProj, kAryIsom_step k t m d r hk (Finset.mem_range.mp hr), star_mul,
                  kAryProj]
                simp only [mul_assoc]
          _ = t d * (∑ r ∈ Finset.range (k ^ m), kAryProj k t m r) * star (t d) := by
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = t d * star (t d) := by rw [ih, mul_one]
      rw [Finset.sum_congr rfl hinner]
      exact ht.2.2
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

theorem isCuntzTuple_kAryIsom {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m : ℕ) :
    IsCuntzTuple (k ^ m) (kAryIsom k t m) :=
  ⟨fun i hi ↦ kAryIsom_star_mul ht m i hi,
    fun i hi j hj hne ↦ kAryIsom_star_mul_of_ne ht m i j hi hj hne, kAryProj_sum ht m⟩

/-- Refinement of a level-`m` `k`-ary cell into `k` level-`(m + 1)` subcells. -/
theorem kAryProj_refine {k : ℕ} {t : ℕ → A} (ht : IsCuntzTuple k t) (m i : ℕ) (hi : i < k ^ m) :
    kAryProj k t m i = ∑ d ∈ Finset.range k, kAryProj k t (m + 1) (i * k + d) := by
  by_cases hnt : Nontrivial A
  · have hk : 0 < k := ht.one_le
    calc
      kAryProj k t m i = kAryIsom k t m i * 1 * star (kAryIsom k t m i) := by rw [mul_one, kAryProj]
      _ = kAryIsom k t m i * (∑ d ∈ Finset.range k, t d * star (t d)) * star (kAryIsom k t m i) :=
            by rw [ht.2.2]
      _ = ∑ d ∈ Finset.range k, kAryProj k t (m + 1) (i * k + d) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            rw [kAryProj, kAryIsom_mul_right hk t m i d hi (Finset.mem_range.mp hd), star_mul]
            simp only [mul_assoc]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- Closed gauge-invariant UHF `k^∞` core generated by all `k`-ary matrix units
`kAryIsom k t m i * star (kAryIsom k t m j)`. -/
noncomputable def kAryCore (k : ℕ) (t : ℕ → A) : StarSubalgebra ℂ A :=
  StarSubalgebra.topologicalClosure
    (StarAlgebra.adjoin ℂ
      { u : A | ∃ m i j : ℕ, i < k ^ m ∧ j < k ^ m ∧
          u = kAryIsom k t m i * star (kAryIsom k t m j) })

theorem kAryCore_closed (k : ℕ) (t : ℕ → A) : IsClosed (kAryCore k t : Set A) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem kAryUnit_mem_kAryCore (k : ℕ) (t : ℕ → A) (m i j : ℕ)
    (hi : i < k ^ m) (hj : j < k ^ m) :
    kAryIsom k t m i * star (kAryIsom k t m j) ∈ kAryCore k t :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨m, i, j, hi, hj, rfl⟩)

theorem kAryProj_mem_kAryCore (k : ℕ) (t : ℕ → A) (m i : ℕ) (hi : i < k ^ m) :
    kAryProj k t m i ∈ kAryCore k t :=
  kAryUnit_mem_kAryCore k t m i i hi hi

/-- Predicate asserting that `t : ℕ → A` is a `k`-fold Cuntz upper-triangular splitting of a
subspace `D : Submodule ℂ A`. -/
def IsDirKSplitting (D : Submodule ℂ A) (k : ℕ) (t : ℕ → A) : Prop :=
  IsCuntzTuple k t ∧
  (∀ x : A, x ∈ D ↔
    (∀ i < k, star (t i) * x * t i ∈ D) ∧
    (∀ i < k, ∀ j < k, j < i → star (t i) * x * t j = 0))

/-- Strictly upper-triangular `k`-ary matrix units `V_{m,i} * V_{m,j}*` (`i < j < k ^ m`) belong to
`D` for every `k`-fold `Dir`-splitting `t`. -/
theorem IsDirKSplitting.kAryUnit_mem {D : Submodule ℂ A} {k : ℕ} {t : ℕ → A}
    (ht : IsDirKSplitting D k t) (m i j : ℕ) (hij : i < j) (hj : j < k ^ m) :
    kAryIsom k t m i * star (kAryIsom k t m j) ∈ D := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero] at hj
    omega
  | succ m ih =>
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, zero_pow (Nat.succ_ne_zero m)] at hj
      omega
    have hpow : 0 < k ^ m := pow_pos hk m
    have hi : i < k ^ (m + 1) := hij.trans hj
    have hdi : i / k ^ m < k := by
      rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
      exact hi
    have hdj : j / k ^ m < k := by
      rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
      exact hj
    have hri : i % k ^ m < k ^ m := Nat.mod_lt i hpow
    have hrj : j % k ^ m < k ^ m := Nat.mod_lt j hpow
    have hdle : i / k ^ m ≤ j / k ^ m := Nat.div_le_div_right hij.le
    unfold kAryIsom
    rw [star_mul]
    have heq : t (i / k ^ m) * kAryIsom k t m (i % k ^ m) *
        (star (kAryIsom k t m (j % k ^ m)) * star (t (j / k ^ m))) =
        t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
          star (t (j / k ^ m)) := by simp only [mul_assoc]
    rw [heq, ht.2]
    refine ⟨fun p hp ↦ ?_, fun p hp q hq hqp ↦ ?_⟩
    · by_cases hpi : p = i / k ^ m
      · by_cases hpj : p = j / k ^ m
        · have hdeq : i / k ^ m = j / k ^ m := hpi.symm.trans hpj
          have hrl : i % k ^ m < j % k ^ m := by
            have h1 := Nat.div_add_mod i (k ^ m)
            have h2 := Nat.div_add_mod j (k ^ m)
            rw [hdeq] at h1
            omega
          have hred : star (t p) *
              (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                star (t (j / k ^ m))) * t p =
              kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m)) := by
            rw [← hpi, ← hpj]
            calc
              star (t p) *
                  (t p * (kAryIsom k t m (i % k ^ m) *
                    star (kAryIsom k t m (j % k ^ m))) *
                    star (t p)) * t p
                = (star (t p) * t p) *
                    (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                    (star (t p) * t p) := by simp only [mul_assoc]
              _ = kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m)) := by
                    rw [ht.1.1 p hp, one_mul, mul_one]
          rw [hred]
          exact ih (i % k ^ m) (j % k ^ m) hrl hrj
        · have h0 : star (t p) *
              (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                star (t (j / k ^ m))) * t p = 0 := by
            calc
              star (t p) *
                  (t (i / k ^ m) *
                    (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                    star (t (j / k ^ m))) * t p
                = star (t p) * t (i / k ^ m) *
                    (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                    (star (t (j / k ^ m)) * t p) := by simp only [mul_assoc]
              _ = 0 := by rw [ht.1.2.1 _ hdj p hp (Ne.symm hpj), mul_zero]
          rw [h0]
          exact D.zero_mem
      · have h0 : star (t p) *
            (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
              star (t (j / k ^ m))) * t p = 0 := by
          calc
            star (t p) *
                (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                  star (t (j / k ^ m))) * t p
              = (star (t p) * t (i / k ^ m)) *
                  (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m)) *
                    star (t (j / k ^ m)) * t p) := by simp only [mul_assoc]
            _ = 0 := by rw [ht.1.2.1 p hp _ hdi hpi, zero_mul]
        rw [h0]
        exact D.zero_mem
    · by_cases hpi : p = i / k ^ m
      · have hqj : j / k ^ m ≠ q := by omega
        calc
          star (t p) *
              (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                star (t (j / k ^ m))) * t q
            = star (t p) * t (i / k ^ m) *
                (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                (star (t (j / k ^ m)) * t q) := by simp only [mul_assoc]
          _ = 0 := by rw [ht.1.2.1 _ hdj q hq hqj, mul_zero]
      · calc
          star (t p) *
              (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m))) *
                star (t (j / k ^ m))) * t q
            = (star (t p) * t (i / k ^ m)) *
                (kAryIsom k t m (i % k ^ m) * star (kAryIsom k t m (j % k ^ m)) *
                  star (t (j / k ^ m)) * t q) := by simp only [mul_assoc]
          _ = 0 := by rw [ht.1.2.1 p hp _ hdi hpi, zero_mul]

/-- Refining every slot uniformly by `m ≥ 1` steps preserves `IsDirKSplitting`. -/
theorem IsDirKSplitting.kAryIsom_splitting [Nontrivial A] {D : Submodule ℂ A} {k : ℕ} {t : ℕ → A}
    (ht : IsDirKSplitting D k t) {m : ℕ} (hm : 1 ≤ m) :
    IsDirKSplitting D (k ^ m) (kAryIsom k t m) := by
  have hk : 0 < k := ht.1.one_le
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨isCuntzTuple_kAryIsom ht.1 1, ?_⟩
      intro x
      simpa [kAryIsom] using ht.2 x
    | succ m =>
      have ihm := ih (Nat.succ_pos m)
      have hpow : 0 < k ^ (m + 1) := pow_pos hk (m + 1)
      have hlt_step : ∀ a < k, ∀ b < k ^ (m + 1), a * k ^ (m + 1) + b < k ^ (m + 2) := by
        intro a ha b hb
        have hle : a + 1 ≤ k := ha
        calc
          a * k ^ (m + 1) + b < a * k ^ (m + 1) + k ^ (m + 1) := Nat.add_lt_add_left hb _
          _ = (a + 1) * k ^ (m + 1) := by ring
          _ ≤ k * k ^ (m + 1) := Nat.mul_le_mul_right _ hle
          _ = k ^ (m + 2) := (pow_succ' k (m + 1)).symm
      refine ⟨isCuntzTuple_kAryIsom ht.1 (m + 2), ?_⟩
      intro x
      constructor
      · intro hx
        have htop := (ht.2 x).mp hx
        refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
        · have hd : i / k ^ (m + 1) < k := by
            rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
            exact hi
          have hr : i % k ^ (m + 1) < k ^ (m + 1) := Nat.mod_lt i hpow
          have hsub := ((ihm.2 (star (t (i / k ^ (m + 1))) * x * t (i / k ^ (m + 1)))).mp
            (htop.1 _ hd)).1 _ hr
          unfold kAryIsom
          rw [star_mul]
          simpa only [mul_assoc] using hsub
        · have hdi : i / k ^ (m + 1) < k := by
            rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
            exact hi
          have hdj : j / k ^ (m + 1) < k := by
            rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
            exact hj
          have hri : i % k ^ (m + 1) < k ^ (m + 1) := Nat.mod_lt i hpow
          have hrj : j % k ^ (m + 1) < k ^ (m + 1) := Nat.mod_lt j hpow
          unfold kAryIsom
          rw [star_mul]
          by_cases hdeq : i / k ^ (m + 1) = j / k ^ (m + 1)
          · have hrlt : j % k ^ (m + 1) < i % k ^ (m + 1) := by
              have h1 := Nat.div_add_mod i (k ^ (m + 1))
              have h2 := Nat.div_add_mod j (k ^ (m + 1))
              rw [hdeq] at h1
              omega
            have hsub := ((ihm.2 (star (t (i / k ^ (m + 1))) * x * t (i / k ^ (m + 1)))).mp
              (htop.1 _ hdi)).2 _ hri _ hrj hrlt
            rw [← hdeq]
            simpa only [mul_assoc] using hsub
          · have hdlt : j / k ^ (m + 1) < i / k ^ (m + 1) := by
              have hle := Nat.div_le_div_right hji.le (c := k ^ (m + 1))
              omega
            have h0 := htop.2 _ hdi _ hdj hdlt
            calc
              star (kAryIsom k t (m + 1) (i % k ^ (m + 1))) * star (t (i / k ^ (m + 1))) * x *
                  (t (j / k ^ (m + 1)) * kAryIsom k t (m + 1) (j % k ^ (m + 1)))
                = star (kAryIsom k t (m + 1) (i % k ^ (m + 1))) *
                    (star (t (i / k ^ (m + 1))) * x * t (j / k ^ (m + 1))) *
                    kAryIsom k t (m + 1) (j % k ^ (m + 1)) := by simp only [mul_assoc]
              _ = 0 := by rw [h0, mul_zero, zero_mul]
      · rintro ⟨hdiag, hlow⟩
        rw [ht.2]
        refine ⟨fun d hd ↦ ?_, fun d₁ hd₁ d₂ hd₂ hd21 ↦ ?_⟩
        · rw [ihm.2]
          refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hr21 ↦ ?_⟩
          · have h := hdiag (d * k ^ (m + 1) + r) (hlt_step d hd r hr)
            rw [kAryIsom_step k t (m + 1) d r hk hr, star_mul] at h
            simpa only [mul_assoc] using h
          · have h := hlow (d * k ^ (m + 1) + r₁) (hlt_step d hd r₁ hr₁)
              (d * k ^ (m + 1) + r₂) (hlt_step d hd r₂ hr₂) (by omega)
            rw [kAryIsom_step k t (m + 1) d r₁ hk hr₁,
              kAryIsom_step k t (m + 1) d r₂ hk hr₂, star_mul] at h
            simpa only [mul_assoc] using h
        · calc
            star (t d₁) * x * t d₂
              = 1 * (star (t d₁) * x * t d₂) * 1 := by rw [one_mul, mul_one]
            _ = (∑ r₁ ∈ Finset.range (k ^ (m + 1)), kAryProj k t (m + 1) r₁) *
                  (star (t d₁) * x * t d₂) *
                  (∑ r₂ ∈ Finset.range (k ^ (m + 1)), kAryProj k t (m + 1) r₂) := by
                  rw [kAryProj_sum ht.1 (m + 1)]
            _ = ∑ r₁ ∈ Finset.range (k ^ (m + 1)), ∑ r₂ ∈ Finset.range (k ^ (m + 1)),
                  kAryIsom k t (m + 1) r₁ *
                    (star (kAryIsom k t (m + 2) (d₁ * k ^ (m + 1) + r₁)) * x *
                      kAryIsom k t (m + 2) (d₂ * k ^ (m + 1) + r₂)) *
                    star (kAryIsom k t (m + 1) r₂) := by
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
                  rw [kAryIsom_step k t (m + 1) d₁ r₁ hk (Finset.mem_range.mp hr₁),
                    kAryIsom_step k t (m + 1) d₂ r₂ hk (Finset.mem_range.mp hr₂),
                    star_mul, kAryProj, kAryProj]
                  simp only [mul_assoc]
            _ = 0 := by
                  refine Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun r₂ hr₂ ↦ ?_
                  have hr₁' := Finset.mem_range.mp hr₁
                  have hr₂' := Finset.mem_range.mp hr₂
                  have horder : d₂ * k ^ (m + 1) + r₂ < d₁ * k ^ (m + 1) + r₁ := by
                    have hle : d₂ + 1 ≤ d₁ := hd21
                    calc
                      d₂ * k ^ (m + 1) + r₂ < d₂ * k ^ (m + 1) + k ^ (m + 1) :=
                        Nat.add_lt_add_left hr₂' _
                      _ = (d₂ + 1) * k ^ (m + 1) := by ring
                      _ ≤ d₁ * k ^ (m + 1) := Nat.mul_le_mul_right _ hle
                      _ ≤ d₁ * k ^ (m + 1) + r₁ := Nat.le_add_right _ _
                  rw [hlow _ (hlt_step d₁ hd₁ r₁ hr₁') _ (hlt_step d₂ hd₂ r₂ hr₂') horder,
                    mul_zero, zero_mul]

/-- Local refinement replacing slot `p` of an `n`-tuple `t` with the `r` sub-slots
`t p * u 0, …, t p * u (r - 1)`. -/
def refineTuple (p r : ℕ) (t u : ℕ → A) : ℕ → A := fun i ↦
  if i < p then t i
  else if i < p + r then t p * u (i - p)
  else t (i + 1 - r)

/-- Locally refining slot `p < n` of `IsDirKSplitting D n t` by `IsDirKSplitting D r u` yields
`IsDirKSplitting D (n + r - 1) (refineTuple p r t u)`. -/
theorem IsDirKSplitting.refine_at [Nontrivial A] {D : Submodule ℂ A} {n r p : ℕ} {t u : ℕ → A}
    (ht : IsDirKSplitting D n t) (hp : p < n) (hu : IsDirKSplitting D r u) :
    IsDirKSplitting D (n + r - 1) (refineTuple p r t u) := by
  have hn1 : 1 ≤ n := ht.1.one_le
  have hr1 : 1 ≤ r := hu.1.one_le
  have hlt : ∀ i, i < p → refineTuple p r t u i = t i := fun i hi ↦ by
    simp [refineTuple, hi]
  have hmid : ∀ i, p ≤ i → i < p + r → refineTuple p r t u i = t p * u (i - p) := fun i h1 h2 ↦ by
    have hnot : ¬ (i < p) := by omega
    simp [refineTuple, hnot, h2]
  have hgt : ∀ i, p + r ≤ i → refineTuple p r t u i = t (i + 1 - r) := fun i h1 ↦ by
    have hnot1 : ¬ (i < p) := by omega
    have hnot2 : ¬ (i < p + r) := by omega
    simp [refineTuple, hnot1, hnot2]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    by_cases h1 : i < p
    · rw [hlt i h1]
      exact ht.1.1 i (by omega)
    · by_cases h2 : i < p + r
      · rw [hmid i (by omega) h2, star_mul]
        calc
          star (u (i - p)) * star (t p) * (t p * u (i - p))
            = star (u (i - p)) * (star (t p) * t p) * u (i - p) := by simp only [mul_assoc]
          _ = star (u (i - p)) * u (i - p) := by rw [ht.1.1 p hp, mul_one]
          _ = 1 := hu.1.1 (i - p) (by omega)
      · rw [hgt i (by omega)]
        exact ht.1.1 (i + 1 - r) (by omega)
  · intro i hi j hj hne
    by_cases hi1 : i < p <;> by_cases hj1 : j < p
    · rw [hlt i hi1, hlt j hj1]
      exact ht.1.2.1 i (by omega) j (by omega) hne
    · by_cases hj2 : j < p + r
      · rw [hlt i hi1, hmid j (by omega) hj2, ← mul_assoc,
          ht.1.2.1 i (by omega) p hp (by omega), zero_mul]
      · rw [hlt i hi1, hgt j (by omega)]
        exact ht.1.2.1 i (by omega) (j + 1 - r) (by omega) (by omega)
    · by_cases hi2 : i < p + r
      · rw [hmid i (by omega) hi2, hlt j hj1, star_mul, mul_assoc,
          ht.1.2.1 p hp j (by omega) (by omega), mul_zero]
      · rw [hgt i (by omega), hlt j hj1]
        exact ht.1.2.1 (i + 1 - r) (by omega) j (by omega) (by omega)
    · by_cases hi2 : i < p + r <;> by_cases hj2 : j < p + r
      · rw [hmid i (by omega) hi2, hmid j (by omega) hj2, star_mul]
        calc
          star (u (i - p)) * star (t p) * (t p * u (j - p))
            = star (u (i - p)) * (star (t p) * t p) * u (j - p) := by simp only [mul_assoc]
          _ = star (u (i - p)) * u (j - p) := by rw [ht.1.1 p hp, mul_one]
          _ = 0 := hu.1.2.1 (i - p) (by omega) (j - p) (by omega) (by omega)
      · rw [hmid i (by omega) hi2, hgt j (by omega), star_mul, mul_assoc,
          ht.1.2.1 p hp (j + 1 - r) (by omega) (by omega), mul_zero]
      · rw [hgt i (by omega), hmid j (by omega) hj2, ← mul_assoc,
          ht.1.2.1 (i + 1 - r) (by omega) p hp (by omega), zero_mul]
      · rw [hgt i (by omega), hgt j (by omega)]
        exact ht.1.2.1 (i + 1 - r) (by omega) (j + 1 - r) (by omega) (by omega)
  · have hsplit1 : n + r - 1 = (p + r) + (n - 1 - p) := by omega
    have hsplit2 : n = (p + 1) + (n - 1 - p) := by omega
    rw [hsplit1, Finset.sum_range_add, Finset.sum_range_add]
    have hs1 : ∑ i ∈ Finset.range p, refineTuple p r t u i * star (refineTuple p r t u i) =
        ∑ i ∈ Finset.range p, t i * star (t i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hlt i (Finset.mem_range.mp hi)]
    have hs2 : ∑ j ∈ Finset.range r,
        refineTuple p r t u (p + j) * star (refineTuple p r t u (p + j)) = t p * star (t p) := by
      calc
        ∑ j ∈ Finset.range r, refineTuple p r t u (p + j) * star (refineTuple p r t u (p + j))
          = ∑ j ∈ Finset.range r, t p * (u j * star (u j)) * star (t p) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [hmid (p + j) (by omega) (by have := Finset.mem_range.mp hj; omega),
                Nat.add_sub_cancel_left, star_mul]
              simp only [mul_assoc]
        _ = t p * (∑ j ∈ Finset.range r, u j * star (u j)) * star (t p) := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = t p * star (t p) := by rw [hu.1.2.2, mul_one]
    have hs3 : ∑ j ∈ Finset.range (n - 1 - p),
        refineTuple p r t u (p + r + j) * star (refineTuple p r t u (p + r + j)) =
        ∑ j ∈ Finset.range (n - 1 - p), t (p + 1 + j) * star (t (p + 1 + j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : p + r + j + 1 - r = p + 1 + j := by omega
      rw [hgt (p + r + j) (by omega), hidx]
    rw [hs1, hs2, hs3, ← Finset.sum_range_succ, ← Finset.sum_range_add, ← hsplit2]
    exact ht.1.2.2
  · intro x
    rw [ht.2 x]
    constructor
    · rintro ⟨hdiag, hlow⟩
      have hp_dir := (hu.2 (star (t p) * x * t p)).mp (hdiag p hp)
      refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
      · by_cases h1 : i < p
        · rw [hlt i h1]
          exact hdiag i (by omega)
        · by_cases h2 : i < p + r
          · rw [hmid i (by omega) h2, star_mul]
            simpa only [mul_assoc] using hp_dir.1 (i - p) (by omega)
          · rw [hgt i (by omega)]
            exact hdiag (i + 1 - r) (by omega)
      · by_cases hi1 : i < p
        · rw [hlt i hi1, hlt j (by omega)]
          exact hlow i (by omega) j (by omega) hji
        · by_cases hi2 : i < p + r
          · by_cases hj1 : j < p
            · rw [hmid i (by omega) hi2, hlt j hj1, star_mul]
              calc
                star (u (i - p)) * star (t p) * x * t j
                  = star (u (i - p)) * (star (t p) * x * t j) := by simp only [mul_assoc]
                _ = 0 := by rw [hlow p hp j (by omega) (by omega), mul_zero]
            · rw [hmid i (by omega) hi2, hmid j (by omega) (by omega), star_mul]
              simpa only [mul_assoc] using hp_dir.2 (i - p) (by omega) (j - p) (by omega) (by omega)
          · by_cases hj1 : j < p
            · rw [hgt i (by omega), hlt j hj1]
              exact hlow (i + 1 - r) (by omega) j (by omega) (by omega)
            · by_cases hj2 : j < p + r
              · rw [hgt i (by omega), hmid j (by omega) hj2]
                calc
                  star (t (i + 1 - r)) * x * (t p * u (j - p))
                    = (star (t (i + 1 - r)) * x * t p) * u (j - p) := by simp only [mul_assoc]
                  _ = 0 := by rw [hlow (i + 1 - r) (by omega) p hp (by omega), zero_mul]
              · rw [hgt i (by omega), hgt j (by omega)]
                exact hlow (i + 1 - r) (by omega) (j + 1 - r) (by omega) (by omega)
    · rintro ⟨hdiag', hlow'⟩
      refine ⟨fun a ha ↦ ?_, fun a ha b hb hba ↦ ?_⟩
      · by_cases h1 : a < p
        · have h := hdiag' a (by omega)
          rwa [hlt a h1] at h
        · by_cases h2 : a = p
          · subst h2
            rw [hu.2]
            refine ⟨fun c hc ↦ ?_, fun c hc d hd hdc ↦ ?_⟩
            · have h := hdiag' (a + c) (by omega)
              rw [hmid (a + c) (by omega) (by omega), Nat.add_sub_cancel_left, star_mul] at h
              simpa only [mul_assoc] using h
            · have h := hlow' (a + c) (by omega) (a + d) (by omega) (by omega)
              rw [hmid (a + c) (by omega) (by omega), hmid (a + d) (by omega) (by omega),
                Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, star_mul] at h
              simpa only [mul_assoc] using h
          · have h := hdiag' (a + r - 1) (by omega)
            have hidx : a + r - 1 + 1 - r = a := by omega
            rw [hgt (a + r - 1) (by omega), hidx] at h
            exact h
      · by_cases ha1 : a < p
        · have h := hlow' a (by omega) b (by omega) hba
          rwa [hlt a ha1, hlt b (by omega)] at h
        · by_cases ha2 : a = p
          · subst ha2
            calc
              star (t a) * x * t b
                = (∑ c ∈ Finset.range r, u c * star (u c)) * (star (t a) * x * t b) := by
                    rw [hu.1.2.2, one_mul]
              _ = ∑ c ∈ Finset.range r,
                    u c * (star (refineTuple a r t u (a + c)) * x * refineTuple a r t u b) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun c hc ↦ ?_
                    have hc' := Finset.mem_range.mp hc
                    rw [hmid (a + c) (by omega) (by omega), Nat.add_sub_cancel_left, hlt b hba,
                      star_mul]
                    simp only [mul_assoc]
              _ = 0 := by
                    refine Finset.sum_eq_zero fun c hc ↦ ?_
                    have hc' := Finset.mem_range.mp hc
                    rw [hlow' (a + c) (by omega) b (by omega) (by omega), mul_zero]
          · by_cases hb1 : b < p
            · have h := hlow' (a + r - 1) (by omega) b (by omega) (by omega)
              have hidx : a + r - 1 + 1 - r = a := by omega
              rwa [hgt (a + r - 1) (by omega), hidx, hlt b hb1] at h
            · by_cases hb2 : b = p
              · subst hb2
                calc
                  star (t a) * x * t b
                    = (star (t a) * x * t b) * ∑ d ∈ Finset.range r, u d * star (u d) := by
                        rw [hu.1.2.2, mul_one]
                  _ = ∑ d ∈ Finset.range r,
                        (star (refineTuple b r t u (a + r - 1)) * x *
                          refineTuple b r t u (b + d)) * star (u d) := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun d hd ↦ ?_
                        have hd' := Finset.mem_range.mp hd
                        have hidx : a + r - 1 + 1 - r = a := by omega
                        rw [hgt (a + r - 1) (by omega), hidx, hmid (b + d) (by omega) (by omega),
                          Nat.add_sub_cancel_left]
                        simp only [mul_assoc]
                  _ = 0 := by
                        refine Finset.sum_eq_zero fun d hd ↦ ?_
                        have hd' := Finset.mem_range.mp hd
                        rw [hlow' (a + r - 1) (by omega) (b + d) (by omega) (by omega), zero_mul]
              · have h := hlow' (a + r - 1) (by omega) (b + r - 1) (by omega) (by omega)
                have hidx1 : a + r - 1 + 1 - r = a := by omega
                have hidx2 : b + r - 1 + 1 - r = b := by omega
                rwa [hgt (a + r - 1) (by omega), hidx1, hgt (b + r - 1) (by omega), hidx2] at h

/-- Any two `n`-fold `Dir`-splittings `t₁, t₂` induce a two-sided unitary
`U = ∑ i < n, t₂ i * star (t₁ i)` whose inner automorphism preserves `D` and maps `t₁ i` to `t₂ i`.
-/
theorem IsDirKSplitting.intertwining_unitary {D : Submodule ℂ A} {n : ℕ} {t₁ t₂ : ℕ → A}
    (h1 : IsDirKSplitting D n t₁) (h2 : IsDirKSplitting D n t₂) :
    let U : A := ∑ i ∈ Finset.range n, t₂ i * star (t₁ i)
    star U * U = 1 ∧ U * star U = 1 ∧
      (∀ i < n, U * t₁ i = t₂ i) ∧
      (∀ i < n, star U * t₂ i = t₁ i) ∧
      (∀ x : A, U * x * star U ∈ D ↔ x ∈ D) := by
  intro U
  have hUt₁ : ∀ i < n, U * t₁ i = t₂ i := by
    intro i hi
    change (∑ r ∈ Finset.range n, t₂ r * star (t₁ r)) * t₁ i = t₂ i
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [mul_assoc, h1.1.1 i hi, mul_one]
    · intro r hr hne
      rw [mul_assoc, h1.1.2.1 r (Finset.mem_range.mp hr) i hi hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  have hsUt₂ : ∀ i < n, star U * t₂ i = t₁ i := by
    intro i hi
    have hstarU : star U = ∑ r ∈ Finset.range n, t₁ r * star (t₂ r) := by
      simp [U, star_sum, star_mul]
    rw [hstarU, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [mul_assoc, h2.1.1 i hi, mul_one]
    · intro r hr hne
      rw [mul_assoc, h2.1.2.1 r (Finset.mem_range.mp hr) i hi hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  have hU_left : star U * U = 1 := by
    change star U * ∑ i ∈ Finset.range n, t₂ i * star (t₁ i) = 1
    rw [Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range n, star U * (t₂ i * star (t₁ i)) = t₁ i * star (t₁ i) := by
      intro i hi
      rw [← mul_assoc, hsUt₂ i (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl hterm]
    exact h1.1.2.2
  have hU_right : U * star U = 1 := by
    have hstarU : star U = ∑ i ∈ Finset.range n, t₁ i * star (t₂ i) := by
      simp [U, star_sum, star_mul]
    rw [hstarU, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range n, U * (t₁ i * star (t₂ i)) = t₂ i * star (t₂ i) := by
      intro i hi
      rw [← mul_assoc, hUt₁ i (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl hterm]
    exact h2.1.2.2
  have hdir : ∀ x : A, U * x * star U ∈ D ↔ x ∈ D := by
    intro x
    rw [h2.2, h1.2]
    have hconj : ∀ i < n, ∀ j < n,
        star (t₂ i) * (U * x * star U) * t₂ j = star (t₁ i) * x * t₁ j := by
      intro i hi j hj
      have hst : star (t₂ i) * U = star (t₁ i) := by
        have h := congrArg star (hsUt₂ i hi)
        rw [star_mul, star_star] at h
        exact h
      calc
        star (t₂ i) * (U * x * star U) * t₂ j
          = (star (t₂ i) * U) * x * (star U * t₂ j) := by simp only [mul_assoc]
        _ = star (t₁ i) * x * t₁ j := by rw [hst, hsUt₂ j hj]
    constructor
    · rintro ⟨hd, hl⟩
      refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
      · rw [← hconj i hi i hi]
        exact hd i hi
      · rw [← hconj i hi j hj]
        exact hl i hi j hj hji
    · rintro ⟨hd, hl⟩
      refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
      · rw [hconj i hi i hi]
        exact hd i hi
      · rw [hconj i hi j hj]
        exact hl i hi j hj hji
  exact ⟨hU_left, hU_right, hUt₁, hsUt₂, hdir⟩

end GeneralCStar

section GeneralStates

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
/-- Nonnegativity of a positive linear functional on positive elements. -/
theorem posMap_nonneg (ω : A →ₚ[ℂ] ℂ) {x : A} (hx : (0 : A) ≤ x) : (0 : ℂ) ≤ ω x := by
  simpa using ω.monotone' hx

/-- Every positive linear functional on a unital C⋆-algebra is hermitian. -/
theorem posMap_star (ω : A →ₚ[ℂ] ℂ) (x : A) : ω (star x) = star (ω x) := by
  have h1 := gns_expectation ω (star x)
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, gns_expectation] at h1
  exact h1.symm

/-- Automatic norm bound `‖ω x‖ ≤ (ω 1).re * ‖x‖` for every positive linear functional `ω`. -/
theorem norm_posMap_le (ω : A →ₚ[ℂ] ℂ) (x : A) : ‖ω x‖ ≤ (ω 1).re * ‖x‖ := by
  rw [← gns_expectation ω x]
  calc
    ‖⟪gnsCyclicVector ω, ω.gnsStarAlgHom x (gnsCyclicVector ω)⟫_ℂ‖
      ≤ ‖gnsCyclicVector ω‖ * ‖ω.gnsStarAlgHom x (gnsCyclicVector ω)‖ := norm_inner_le_norm _ _
    _ ≤ ‖gnsCyclicVector ω‖ * (‖ω.gnsStarAlgHom x‖ * ‖gnsCyclicVector ω‖) :=
        mul_le_mul_of_nonneg_left ((ω.gnsStarAlgHom x).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖gnsCyclicVector ω‖ * (‖x‖ * ‖gnsCyclicVector ω‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom x)
            (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖gnsCyclicVector ω‖ ^ 2 * ‖x‖ := by ring
    _ = (ω 1).re * ‖x‖ := by rw [gns_cyclicVector_norm_sq]

/-- Norm bound `‖ω x‖ ≤ ‖x‖` for every normalized state (`ω 1 = 1`). -/
theorem norm_posMap_le_of_state {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (x : A) : ‖ω x‖ ≤ ‖x‖ := by
  simpa [h1] using norm_posMap_le ω x

/-- Continuous dual functional attached to any positive linear functional `ω : A →ₚ[ℂ] ℂ`. -/
noncomputable def posMapCLM (ω : A →ₚ[ℂ] ℂ) : StrongDual ℂ A :=
  LinearMap.mkContinuous ω.toLinearMap (ω 1).re (norm_posMap_le ω)

@[simp]
theorem posMapCLM_apply (ω : A →ₚ[ℂ] ℂ) (x : A) : posMapCLM ω x = ω x :=
  rfl

theorem posMap_continuous (ω : A →ₚ[ℂ] ℂ) : Continuous ω :=
  (posMapCLM ω).continuous

/-- Any contractive normalized continuous linear functional on a unital C⋆-algebra is positive. -/
noncomputable def posMapOfCLM {φ : StrongDual ℂ A} (h1 : φ 1 = 1) (hnorm : ‖φ‖ ≤ 1) :
    A →ₚ[ℂ] ℂ where
  toLinearMap := φ.toLinearMap
  monotone' := by
    have h1ne : (1 : A) ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have : Nontrivial A := ⟨⟨1, 0, h1ne⟩⟩
    have hnorm_eq : ‖φ‖ = 1 := le_antisymm hnorm (by
      have h := φ.le_opNorm 1
      rw [h1, norm_one, norm_one, mul_one] at h
      exact h)
    exact ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
      (by rw [hnorm_eq, h1, Complex.ofReal_one])

@[simp]
theorem posMapOfCLM_apply {φ : StrongDual ℂ A} (h1 : φ 1 = 1) (hnorm : ‖φ‖ ≤ 1) (x : A) :
    posMapOfCLM h1 hnorm x = φ x :=
  rfl

omit [StarOrderedRing A] in
/-- Any observable that is odd under a `ω`-preserving `*-algebra` automorphism has zero
expectation. -/
theorem posMap_eq_zero_of_aut_odd {ω : A →ₚ[ℂ] ℂ} {Φ : A ≃⋆ₐ[ℂ] A}
    (hinv : ∀ x : A, ω (Φ x) = ω x) {x : A} (hx : Φ x = -x) :
    ω x = 0 := by
  have h := hinv x
  rw [hx, map_neg] at h
  have h2 : (2 : ℂ) * ω x = 0 := by
    rw [two_mul]
    calc
      ω x + ω x = -ω x + ω x := by rw [h]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The centralizer `*-subalgebra` `{ a : A | ∀ y : A, ω (a * y) = ω (y * a) }` of a positive
linear functional `ω : A →ₚ[ℂ] ℂ`. -/
def stateCentralizer (ω : A →ₚ[ℂ] ℂ) : StarSubalgebra ℂ A where
  carrier := { a : A | ∀ y : A, ω (a * y) = ω (y * a) }
  mul_mem' := fun {u v} hu hv z ↦ by
    calc
      ω ((u * v) * z) = ω (u * (v * z)) := by rw [mul_assoc]
      _ = ω ((v * z) * u) := hu (v * z)
      _ = ω (v * (z * u)) := by rw [mul_assoc]
      _ = ω ((z * u) * v) := hv (z * u)
      _ = ω (z * (u * v)) := by rw [mul_assoc]
  one_mem' := fun z ↦ by rw [one_mul, mul_one]
  add_mem' := fun {u v} hu hv z ↦ by rw [add_mul, mul_add, map_add, map_add, hu z, hv z]
  zero_mem' := fun z ↦ by rw [zero_mul, mul_zero]
  algebraMap_mem' := fun c z ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  star_mem' := fun {u} hu z ↦ by
    have h := congrArg star (hu (star z))
    rw [← posMap_star ω, ← posMap_star ω, star_mul, star_mul, star_star] at h
    exact h.symm

@[simp]
theorem mem_stateCentralizer_iff {ω : A →ₚ[ℂ] ℂ} {a : A} :
    a ∈ stateCentralizer ω ↔ ∀ y : A, ω (a * y) = ω (y * a) :=
  Iff.rfl

/-- `stateCentralizer ω` is norm-closed inside `A`. -/
theorem stateCentralizer_closed (ω : A →ₚ[ℂ] ℂ) : IsClosed (stateCentralizer ω : Set A) := by
  have heq : (stateCentralizer ω : Set A) =
      ⋂ z : A, { u : A | posMapCLM ω (u * z) = posMapCLM ω (z * u) } := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, mem_stateCentralizer_iff,
      posMapCLM_apply]
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_eq
    ((posMapCLM ω).continuous.comp (continuous_id.mul continuous_const))
    ((posMapCLM ω).continuous.comp (continuous_const.mul continuous_id))

/-- Every positive element of `stateCentralizer ω` has a self-adjoint square root inside
`stateCentralizer ω`. -/
theorem exists_sqrt_mem_stateCentralizer {ω : A →ₚ[ℂ] ℂ} {ρ : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : (0 : A) ≤ ρ) :
    ∃ r : A, r ∈ stateCentralizer ω ∧ IsSelfAdjoint r ∧ r * r = ρ := by
  have : IsClosed (stateCentralizer ω : Set A) := stateCentralizer_closed ω
  have : IsSelfAdjoint ρ := IsSelfAdjoint.of_nonneg hρ
  refine ⟨cfc Real.sqrt ρ, cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) Real.sqrt hρ_cent,
    cfc_predicate Real.sqrt ρ, ?_⟩
  rw [← cfc_mul Real.sqrt Real.sqrt ρ Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) ρ = cfc (id : ℝ → ℝ) ρ :=
    cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hρ hx)
  rw [hcongr, cfc_id ℝ ρ]

/-- Positive centralizer densities induce positive functionals `x ↦ ω (ρ * x)` on all of `A`. -/
theorem posMap_nonneg_mul_star_mul_self_of_mem_stateCentralizer {ω : A →ₚ[ℂ] ℂ} {ρ : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : (0 : A) ≤ ρ) (x : A) :
    (0 : ℂ) ≤ ω (ρ * (star x * x)) := by
  rcases exists_sqrt_mem_stateCentralizer hρ_cent hρ with ⟨r, hr_cent, hr_sa, hr_sq⟩
  have heq : ω (ρ * (star x * x)) = ω (star (x * r) * (x * r)) := by
    calc
      ω (ρ * (star x * x)) = ω ((r * r) * (star x * x)) := by rw [hr_sq]
      _ = ω (r * (r * (star x * x))) := by rw [mul_assoc]
      _ = ω ((r * (star x * x)) * r) := hr_cent _
      _ = ω (star (x * r) * (x * r)) := by
          rw [star_mul, hr_sa.star_eq]
          simp only [mul_assoc]
  rw [heq]
  exact posMap_nonneg ω (star_mul_self_nonneg (x * r))

/-- Monotonicity of `x ↦ ω (ρ * x)` for every positive density `ρ ∈ stateCentralizer ω`. -/
theorem posMap_mul_le_of_mem_stateCentralizer {ω : A →ₚ[ℂ] ℂ} {ρ a b : A}
    (hρ_cent : ρ ∈ stateCentralizer ω) (hρ : (0 : A) ≤ ρ) (hab : a ≤ b) :
    ω (ρ * a) ≤ ω (ρ * b) := by
  let f : A →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ω (ρ * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun c x ↦ by rw [mul_smul_comm, map_smul]; rfl }
  exact monotone_of_nonneg_star_mul_self f
    (fun s ↦ posMap_nonneg_mul_star_mul_self_of_mem_stateCentralizer hρ_cent hρ s) hab

section KFoldKMS

variable {k : ℕ} {t : ℕ → A} {ω : A →ₚ[ℂ] ℂ}

omit [StarOrderedRing A] in
theorem kFold_conj (ht : IsCuntzTuple k t) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    {i j : ℕ} (hi : i < k) (hj : j < k) (y : A) :
    ω (t i * y * star (t j)) = if i = j then (k : ℂ)⁻¹ * ω y else 0 := by
  rw [← hω, kFoldCoarseMap_conj ht hi hj y]
  split_ifs <;> simp

omit [StarOrderedRing A] in
/-- `β = log k` KMS identity `ω (t i * y) = k⁻¹ * ω (y * t i)`. -/
theorem kFold_kms (ht : IsCuntzTuple k t) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    {i : ℕ} (hi : i < k) (y : A) :
    ω (t i * y) = (k : ℂ)⁻¹ * ω (y * t i) := by
  have hdecomp : t i * y = ∑ j ∈ Finset.range k, t i * (y * t j) * star (t j) := by
    calc
      t i * y = t i * y * ∑ j ∈ Finset.range k, t j * star (t j) := by rw [ht.2.2, mul_one]
      _ = ∑ j ∈ Finset.range k, t i * (y * t j) * star (t j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mul_assoc]
  rw [hdecomp, map_sum, Finset.sum_eq_single i]
  · rw [kFold_conj ht hω hi hi, ite_eq_left rfl]
  · intro j hj hne
    rw [kFold_conj ht hω hi (Finset.mem_range.mp hj), ite_eq_right hne.symm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

omit [StarOrderedRing A] in
/-- Inverse `β = log k` KMS identity `ω (star (t i) * y) = k * ω (y * star (t i))`. -/
theorem kFold_kms_star (ht : IsCuntzTuple k t) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    {i : ℕ} (hi : i < k) (y : A) :
    ω (star (t i) * y) = (k : ℂ) * ω (y * star (t i)) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdecomp : y * star (t i) = ∑ j ∈ Finset.range k, t j * (star (t j) * y) * star (t i) := by
    calc
      y * star (t i) = (∑ j ∈ Finset.range k, t j * star (t j)) * y * star (t i) := by
          rw [ht.2.2, one_mul]
      _ = ∑ j ∈ Finset.range k, t j * (star (t j) * y) * star (t i) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mul_assoc]
  have hval : ω (y * star (t i)) = (k : ℂ)⁻¹ * ω (star (t i) * y) := by
    rw [hdecomp, map_sum, Finset.sum_eq_single i]
    · rw [kFold_conj ht hω hi hi, ite_eq_left rfl]
    · intro j hj hne
      rw [kFold_conj ht hω (Finset.mem_range.mp hj) hi, ite_eq_right hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  have hmul := congrArg ((k : ℂ) * ·) hval
  rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul] at hmul
  exact hmul.symm

omit [StarOrderedRing A] in
/-- `β = log k` KMS identity for `kAryIsom k t m i`. -/
theorem kFold_kms_kAryIsom (ht : IsCuntzTuple k t) (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x)
    (m i : ℕ) (hi : i < k ^ m) (y : A) :
    ω (kAryIsom k t m i * y) = ((k : ℂ) ^ m)⁻¹ * ω (y * kAryIsom k t m i) := by
  induction m generalizing i y with
  | zero => simp [kAryIsom]
  | succ m ih =>
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, zero_pow (Nat.succ_ne_zero m)] at hi
      omega
    have hpow : 0 < k ^ m := pow_pos hk m
    have hd : i / k ^ m < k := by
      rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
      exact hi
    have hr : i % k ^ m < k ^ m := Nat.mod_lt i hpow
    unfold kAryIsom
    calc
      ω (t (i / k ^ m) * kAryIsom k t m (i % k ^ m) * y)
        = ω (t (i / k ^ m) * (kAryIsom k t m (i % k ^ m) * y)) := by rw [mul_assoc]
      _ = (k : ℂ)⁻¹ * ω (kAryIsom k t m (i % k ^ m) * (y * t (i / k ^ m))) := by
            rw [kFold_kms ht hω hd, mul_assoc]
      _ = (k : ℂ)⁻¹ * (((k : ℂ) ^ m)⁻¹ * ω (y * t (i / k ^ m) * kAryIsom k t m (i % k ^ m))) := by
            rw [ih (i % k ^ m) hr (y * t (i / k ^ m))]
      _ = ((k : ℂ) ^ (m + 1))⁻¹ * ω (y * (t (i / k ^ m) * kAryIsom k t m (i % k ^ m))) := by
            rw [pow_succ', mul_inv, mul_assoc, mul_assoc]

omit [StarOrderedRing A] in
/-- Inverse `β = log k` KMS identity for `star (kAryIsom k t m i)`. -/
theorem kFold_kms_star_kAryIsom (ht : IsCuntzTuple k t)
    (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) (m i : ℕ) (hi : i < k ^ m) (y : A) :
    ω (star (kAryIsom k t m i) * y) = (k : ℂ) ^ m * ω (y * star (kAryIsom k t m i)) := by
  induction m generalizing i y with
  | zero => simp [kAryIsom]
  | succ m ih =>
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, zero_pow (Nat.succ_ne_zero m)] at hi
      omega
    have hpow : 0 < k ^ m := pow_pos hk m
    have hd : i / k ^ m < k := by
      rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
      exact hi
    have hr : i % k ^ m < k ^ m := Nat.mod_lt i hpow
    unfold kAryIsom
    calc
      ω (star (t (i / k ^ m) * kAryIsom k t m (i % k ^ m)) * y)
        = ω (star (kAryIsom k t m (i % k ^ m)) * (star (t (i / k ^ m)) * y)) := by
            rw [star_mul, mul_assoc]
      _ = (k : ℂ) ^ m * ω (star (t (i / k ^ m)) * (y * star (kAryIsom k t m (i % k ^ m)))) := by
            rw [ih (i % k ^ m) hr (star (t (i / k ^ m)) * y), mul_assoc]
      _ = (k : ℂ) ^ m * ((k : ℂ) * ω (y * star (kAryIsom k t m (i % k ^ m)) *
            star (t (i / k ^ m)))) := by rw [kFold_kms_star ht hω hd]
      _ = (k : ℂ) ^ (m + 1) * ω (y * star (t (i / k ^ m) * kAryIsom k t m (i % k ^ m))) := by
            rw [← mul_assoc, ← pow_succ, star_mul, mul_assoc]

/-- Every `k`-ary matrix unit `V_{m,i} * V_{m,j}*` lies in `stateCentralizer ω`. -/
theorem kAryUnit_mem_stateCentralizer (ht : IsCuntzTuple k t)
    (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) {m i j : ℕ}
    (hi : i < k ^ m) (hj : j < k ^ m) :
    kAryIsom k t m i * star (kAryIsom k t m j) ∈ stateCentralizer ω := by
  intro y
  have hkm : ((k : ℂ) ^ m) ≠ 0 := by
    cases m with
    | zero => simp
    | succ m =>
      have hk : k ≠ 0 := by
        intro hk0
        rw [hk0, zero_pow (Nat.succ_ne_zero m)] at hi
        omega
      exact pow_ne_zero (m + 1) (Nat.cast_ne_zero.mpr hk)
  calc
    ω ((kAryIsom k t m i * star (kAryIsom k t m j)) * y)
      = ω (kAryIsom k t m i * (star (kAryIsom k t m j) * y)) := by rw [mul_assoc]
    _ = ((k : ℂ) ^ m)⁻¹ * ω ((star (kAryIsom k t m j) * y) * kAryIsom k t m i) :=
        kFold_kms_kAryIsom ht hω m i hi _
    _ = ((k : ℂ) ^ m)⁻¹ * ω (star (kAryIsom k t m j) * (y * kAryIsom k t m i)) := by
        rw [mul_assoc]
    _ = ((k : ℂ) ^ m)⁻¹ * ((k : ℂ) ^ m * ω ((y * kAryIsom k t m i) *
          star (kAryIsom k t m j))) := by rw [kFold_kms_star_kAryIsom ht hω m j hj]
    _ = ω (y * (kAryIsom k t m i * star (kAryIsom k t m j))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hkm, one_mul, mul_assoc]

/-- The UHF `k^∞` core `kAryCore k t` is contained in `stateCentralizer ω`. -/
theorem kAryCore_le_stateCentralizer (ht : IsCuntzTuple k t)
    (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) :
    kAryCore k t ≤ stateCentralizer ω := by
  have hadj : StarAlgebra.adjoin ℂ
      { u : A | ∃ m i j : ℕ, i < k ^ m ∧ j < k ^ m ∧
          u = kAryIsom k t m i * star (kAryIsom k t m j) } ≤ stateCentralizer ω := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro u ⟨m, i, j, hi, hj, rfl⟩
    exact kAryUnit_mem_stateCentralizer ht hω hi hj
  exact StarSubalgebra.topologicalClosure_minimal hadj (stateCentralizer_closed ω)

omit [StarOrderedRing A] in
/-- Expectation of any `k`-ary matrix unit `V_{m,i} * V_{m,j}*` in a `k`-fold invariant state. -/
theorem kFold_kAryUnit (ht : IsCuntzTuple k t) (h1 : ω 1 = 1)
    (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) (m i j : ℕ)
    (hi : i < k ^ m) (hj : j < k ^ m) :
    ω (kAryIsom k t m i * star (kAryIsom k t m j)) =
      if i = j then ((k : ℂ) ^ m)⁻¹ else 0 := by
  rw [kFold_kms_kAryIsom ht hω m i hi]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, kAryIsom_star_mul ht m i hi, h1, mul_one]
  · rw [ite_eq_right hij, kAryIsom_star_mul_of_ne ht m j i hj hi (Ne.symm hij), map_zero, mul_zero]

omit [StarOrderedRing A] in
/-- Equal cell weight `ω (kAryProj k t m i) = k⁻ᵐ` at scale `m`. -/
theorem kFold_kAryProj (ht : IsCuntzTuple k t) (h1 : ω 1 = 1)
    (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) (m i : ℕ) (hi : i < k ^ m) :
    ω (kAryProj k t m i) = ((k : ℂ) ^ m)⁻¹ := by
  simpa [kAryProj] using kFold_kAryUnit ht h1 hω m i i hi hi

omit [StarOrderedRing A] in
/-- Same-scale cell weights are equal (`k`-independent ratio `1`). -/
theorem kFold_kAryProj_eq (ht : IsCuntzTuple k t) (h1 : ω 1 = 1)
    (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) (m i j : ℕ)
    (hi : i < k ^ m) (hj : j < k ^ m) :
    ω (kAryProj k t m i) = ω (kAryProj k t m j) := by
  rw [kFold_kAryProj ht h1 hω m i hi, kFold_kAryProj ht h1 hω m j hj]

omit [StarOrderedRing A] in
/-- Every normalized `k`-fold invariant state is non-tracial (`k ≥ 2`). -/
theorem kFold_not_tracial (hk : 2 ≤ k) (ht : IsCuntzTuple k t) (h1 : ω 1 = 1)
    (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) :
    ¬ ∀ x y : A, ω (x * y) = ω (y * x) := by
  intro htr
  have hk0 : 0 < k := by omega
  have h := htr (t 0) (star (t 0))
  have hl : ω (t 0 * star (t 0)) = (k : ℂ)⁻¹ := by
    have h0 := kFold_conj ht hω hk0 hk0 1
    simpa [mul_one, h1] using h0
  have hr : ω (star (t 0) * t 0) = 1 := by rw [ht.1 0 hk0, h1]
  rw [hl, hr] at h
  have hk1 : (k : ℂ) = 1 := inv_eq_one.mp h
  have hk_nat : k = 1 := by exact_mod_cast hk1
  omega

/-- The GNS Hilbert space of any normalized `k`-fold invariant state has rank at least `k ^ m` for
every `m : ℕ`. -/
theorem k_pow_le_rank_gns (ht : IsCuntzTuple k t) (h1 : ω 1 = 1)
    (hω : ∀ x : A, ω (kFoldCoarseMap k t x) = ω x) (m : ℕ) :
    ((k ^ m : ℕ) : Cardinal) ≤ Module.rank ℂ ω.GNS := by
  have hnt : Nontrivial A := ⟨⟨1, 0, fun h10 ↦ by
    have h0 : ω 1 = 0 := by rw [h10, map_zero]
    rw [h1] at h0
    exact one_ne_zero h0⟩⟩
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ht.one_le; omega)
  let v : Fin (k ^ m) → ω.GNS := fun i ↦
    ω.gnsStarAlgHom (kAryProj k t m i.val) (gnsCyclicVector ω)
  have hinner : ∀ i j : Fin (k ^ m),
      ⟪v i, v j⟫_ℂ = if i = j then ((k : ℂ) ^ m)⁻¹ else 0 := by
    intro i j
    dsimp only [v]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← mul_apply_eq_comp, ← map_mul,
      (isProjection_kAryProj ht m i.val i.isLt).2.star_eq, gns_expectation]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, (isProjection_kAryProj ht m i.val i.isLt).1,
        kFold_kAryProj ht h1 hω m i.val i.isLt]
    · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right hij, kAryProj_mul_of_ne ht i.isLt j.isLt hne, map_zero]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ⟪v i, ∑ j : Fin (k ^ m), c j • v j⟫_ℂ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    have hsum : ∑ j : Fin (k ^ m), ⟪v i, c j • v j⟫_ℂ = c i * ((k : ℂ) ^ m)⁻¹ := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, hinner i i, ite_eq_left rfl, mul_comm]
      · intro j _ hji
        rw [inner_smul_right, hinner i j, ite_eq_right (Ne.symm hji), mul_zero]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (pow_ne_zero m hk_ne))
  have hcard := hli.cardinal_lift_le_rank
  rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at hcard
  exact hcard

/-- Existence of a normalized `kFoldCoarseMap`-invariant positive state for any Cuntz `k`-tuple on
a nontrivial C⋆-algebra `A` (unique on `cuntzSubalgebra k t`). -/
theorem exists_kFoldState [Nontrivial A] (ht : IsCuntzTuple k t) :
    ∃ ω : A →ₚ[ℂ] ℂ, ω 1 = 1 ∧ ∀ x : A, ω (kFoldCoarseMap k t x) = ω x := by
  obtain ⟨g, hg_norm, hg_one⟩ := exists_dual_vector ℂ (1 : A) (by simp)
  have hg1 : g 1 = 1 := by simpa using hg_one
  obtain ⟨φ, hφ_norm, hφ_coarse, hφ_fix⟩ := exists_kFoldCoarseMap_invariant ht g
  have hφ1 : φ 1 = 1 := (hφ_fix 1 (kFoldCoarseMap_one ht)).trans hg1
  have hφ_le : ‖φ‖ ≤ 1 := hφ_norm.trans hg_norm.le
  exact ⟨posMapOfCLM hφ1 hφ_le, hφ1, hφ_coarse⟩

/-- For `k ≥ 2`, any two normalized `kFoldCoarseMap`-invariant positive states agree on
`cuntzSubalgebra k t`. -/
theorem kFoldState_eq_on_cuntzSubalgebra (hk : 2 ≤ k) (ht : IsCuntzTuple k t) {ω₁ ω₂ : A →ₚ[ℂ] ℂ}
    (h1 : ω₁ 1 = 1) (h2 : ω₂ 1 = 1)
    (hinv1 : ∀ x : A, ω₁ (kFoldCoarseMap k t x) = ω₁ x)
    (hinv2 : ∀ x : A, ω₂ (kFoldCoarseMap k t x) = ω₂ x) :
    ∀ x ∈ cuntzSubalgebra k t, ω₁ x = ω₂ x := by
  intro x hx
  have heq := kFoldCoarseMap_invariant_eq_smul_on_cuntzSubalgebra hk ht
    (φ₁ := posMapCLM ω₁) (φ₂ := posMapCLM ω₂) hinv1 hinv2 h2 x hx
  simpa [h1] using heq

end KFoldKMS

end GeneralStates

namespace BoundedSystem

variable (B : BoundedSystem.{u})

section SplittingVacuum

variable {B} {s₁ s₂ : B.Alg}

/-- Unique normalized `kFoldCoarseMap`-invariant continuous linear functional determined by a
generating recursive splitting `(s₁, s₂)`. -/
noncomputable def splittingVacuumCLM (hs : B.IsRecursiveSplitting s₁ s₂) : StrongDual ℂ B.Alg :=
  uniqueChoose (existsUnique_kFoldCoarseMap_state le_rfl hs.isCuntzTuple hs.cuntzSubalgebra_eq_top)

theorem splittingVacuumCLM_one (hs : B.IsRecursiveSplitting s₁ s₂) :
    splittingVacuumCLM hs 1 = 1 :=
  (uniqueChoose_spec (existsUnique_kFoldCoarseMap_state le_rfl hs.isCuntzTuple
    hs.cuntzSubalgebra_eq_top)).1

theorem splittingVacuumCLM_coarseMap (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    splittingVacuumCLM hs (kFoldCoarseMap 2 (pairTuple s₁ s₂) x) = splittingVacuumCLM hs x :=
  (uniqueChoose_spec (existsUnique_kFoldCoarseMap_state le_rfl hs.isCuntzTuple
    hs.cuntzSubalgebra_eq_top)).2 x

private theorem splittingVacuumCLM_unique (hs : B.IsRecursiveSplitting s₁ s₂)
    {φ : StrongDual ℂ B.Alg} (h1 : φ 1 = 1)
    (hcoarse : ∀ x : B.Alg, φ (kFoldCoarseMap 2 (pairTuple s₁ s₂) x) = φ x) :
    φ = splittingVacuumCLM hs :=
  uniqueChoose_unique (existsUnique_kFoldCoarseMap_state le_rfl hs.isCuntzTuple
    hs.cuntzSubalgebra_eq_top) ⟨h1, hcoarse⟩

theorem norm_splittingVacuumCLM_le (hs : B.IsRecursiveSplitting s₁ s₂) :
    ‖splittingVacuumCLM hs‖ ≤ 1 := by
  obtain ⟨g, hg_norm, hg_one⟩ := exists_dual_vector ℂ (1 : B.Alg) (by simp)
  have hg1 : g 1 = 1 := by simpa using hg_one
  obtain ⟨φ, hφ_norm, hφ_coarse, hφ_fix⟩ := exists_kFoldCoarseMap_invariant hs.isCuntzTuple g
  have hφ1 : φ 1 = 1 := (hφ_fix 1 (kFoldCoarseMap_one hs.isCuntzTuple)).trans hg1
  have heq : φ = splittingVacuumCLM hs := splittingVacuumCLM_unique hs hφ1 hφ_coarse
  rw [← heq]
  exact hφ_norm.trans hg_norm.le

theorem norm_splittingVacuumCLM (hs : B.IsRecursiveSplitting s₁ s₂) :
    ‖splittingVacuumCLM hs‖ = 1 := by
  refine le_antisymm (norm_splittingVacuumCLM_le hs) ?_
  have h1 := (splittingVacuumCLM hs).le_opNorm 1
  rw [splittingVacuumCLM_one hs, norm_one, norm_one, mul_one] at h1
  exact h1

/-- Unique Klein-4-invariant self-similar `β = log 2` KMS vacuum state determined by a generating
recursive splitting `hs : B.IsRecursiveSplitting s₁ s₂`. -/
noncomputable def splittingVacuum (hs : B.IsRecursiveSplitting s₁ s₂) : B.Alg →ₚ[ℂ] ℂ :=
  posMapOfCLM (splittingVacuumCLM_one hs) (norm_splittingVacuumCLM_le hs)

@[simp]
theorem splittingVacuum_one (hs : B.IsRecursiveSplitting s₁ s₂) :
    splittingVacuum hs 1 = 1 :=
  splittingVacuumCLM_one hs

theorem norm_splittingVacuum_le (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    ‖splittingVacuum hs x‖ ≤ ‖x‖ :=
  norm_posMap_le_of_state (splittingVacuum_one hs) x

@[simp]
theorem splittingVacuum_coarseMap (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    splittingVacuum hs (kFoldCoarseMap 2 (pairTuple s₁ s₂) x) = splittingVacuum hs x :=
  splittingVacuumCLM_coarseMap hs x

/-- Uniqueness (`∃!`) of the normalized `kFoldCoarseMap`-invariant positive state on all of `B.Alg`
for any generating recursive splitting `(s₁, s₂)`. -/
theorem splittingVacuum_existsUnique (hs : B.IsRecursiveSplitting s₁ s₂) :
    ∃! ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧
      ∀ x : B.Alg, ω (kFoldCoarseMap 2 (pairTuple s₁ s₂) x) = ω x := by
  refine ⟨splittingVacuum hs, ⟨splittingVacuum_one hs, splittingVacuum_coarseMap hs⟩, ?_⟩
  rintro ω ⟨h1, hcoarse⟩
  have heq : posMapCLM ω = splittingVacuumCLM hs :=
    splittingVacuumCLM_unique hs h1 hcoarse
  ext x
  exact congrArg (fun φ : StrongDual ℂ B.Alg ↦ φ x) heq

theorem kFoldCoarseMap_pairTuple_apply (x : B.Alg) :
    kFoldCoarseMap 2 (pairTuple s₁ s₂) x =
      ((2 : ℂ)⁻¹) • (star s₁ * x * s₁ + star s₂ * x * s₂) := by
  rw [kFoldCoarseMap_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pairTuple]

theorem kFoldCoarseMap_pairTuple_flipAut (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    kFoldCoarseMap 2 (pairTuple s₁ s₂) (B.flipAut x) =
      B.flipAut (kFoldCoarseMap 2 (pairTuple s₁ s₂) x) := by
  rw [kFoldCoarseMap_pairTuple_apply, kFoldCoarseMap_pairTuple_apply, map_smul, map_add,
    map_mul, map_mul, map_mul, map_mul, map_star, map_star, hs.flipAut_left, hs.flipAut_right,
    add_comm]

theorem kFoldCoarseMap_pairTuple_signAut (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    kFoldCoarseMap 2 (pairTuple s₁ s₂) (B.signAut x) =
      B.signAut (kFoldCoarseMap 2 (pairTuple s₁ s₂) x) := by
  rw [kFoldCoarseMap_pairTuple_apply, kFoldCoarseMap_pairTuple_apply, map_smul, map_add,
    map_mul, map_mul, map_mul, map_mul, map_star, map_star, hs.signAut_left, hs.signAut_right,
    star_neg, star_neg]
  simp only [neg_mul, mul_neg, neg_neg]

theorem kFoldCoarseMap_pairTuple_ctAut (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    kFoldCoarseMap 2 (pairTuple s₁ s₂) (B.ctAut x) =
      B.ctAut (kFoldCoarseMap 2 (pairTuple s₁ s₂) x) := by
  rw [ctAut_apply, ctAut_apply, kFoldCoarseMap_pairTuple_signAut hs,
    kFoldCoarseMap_pairTuple_flipAut hs]

@[simp]
theorem splittingVacuum_flipAut (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    splittingVacuum hs (B.flipAut x) = splittingVacuum hs x := by
  let Φ : B.Alg →L[ℂ] B.Alg :=
    LinearMap.mkContinuous B.flipAut.toAlgEquiv.toLinearEquiv.toLinearMap 1 fun y ↦ by
      change ‖B.flipAut y‖ ≤ 1 * ‖y‖
      rw [B.flipAut_norm, one_mul]
  let φ : StrongDual ℂ B.Alg := (splittingVacuumCLM hs).comp Φ
  have hφ1 : φ 1 = 1 := by
    change splittingVacuumCLM hs (B.flipAut 1) = 1
    rw [map_one, splittingVacuumCLM_one hs]
  have hφc : ∀ y : B.Alg, φ (kFoldCoarseMap 2 (pairTuple s₁ s₂) y) = φ y := fun y ↦ by
    change splittingVacuumCLM hs (B.flipAut (kFoldCoarseMap 2 (pairTuple s₁ s₂) y)) =
      splittingVacuumCLM hs (B.flipAut y)
    rw [← kFoldCoarseMap_pairTuple_flipAut hs, splittingVacuumCLM_coarseMap hs]
  have heq : φ = splittingVacuumCLM hs := splittingVacuumCLM_unique hs hφ1 hφc
  exact congrArg (fun ψ : StrongDual ℂ B.Alg ↦ ψ x) heq

@[simp]
theorem splittingVacuum_signAut (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    splittingVacuum hs (B.signAut x) = splittingVacuum hs x := by
  let Φ : B.Alg →L[ℂ] B.Alg :=
    LinearMap.mkContinuous B.signAut.toAlgEquiv.toLinearEquiv.toLinearMap 1 fun y ↦ by
      change ‖B.signAut y‖ ≤ 1 * ‖y‖
      rw [B.signAut_norm, one_mul]
  let φ : StrongDual ℂ B.Alg := (splittingVacuumCLM hs).comp Φ
  have hφ1 : φ 1 = 1 := by
    change splittingVacuumCLM hs (B.signAut 1) = 1
    rw [map_one, splittingVacuumCLM_one hs]
  have hφc : ∀ y : B.Alg, φ (kFoldCoarseMap 2 (pairTuple s₁ s₂) y) = φ y := fun y ↦ by
    change splittingVacuumCLM hs (B.signAut (kFoldCoarseMap 2 (pairTuple s₁ s₂) y)) =
      splittingVacuumCLM hs (B.signAut y)
    rw [← kFoldCoarseMap_pairTuple_signAut hs, splittingVacuumCLM_coarseMap hs]
  have heq : φ = splittingVacuumCLM hs := splittingVacuumCLM_unique hs hφ1 hφc
  exact congrArg (fun ψ : StrongDual ℂ B.Alg ↦ ψ x) heq

@[simp]
theorem splittingVacuum_ctAut (hs : B.IsRecursiveSplitting s₁ s₂) (x : B.Alg) :
    splittingVacuum hs (B.ctAut x) = splittingVacuum hs x := by
  rw [ctAut_apply, splittingVacuum_signAut hs, splittingVacuum_flipAut hs]

/-- `splittingVacuum hs` vanishes on the entire directed subspace `B.Dir`. -/
theorem splittingVacuum_eq_zero_of_mem_dir (hs : B.IsRecursiveSplitting s₁ s₂)
    {x : B.Alg} (hx : x ∈ B.Dir) :
    splittingVacuum hs x = 0 := by
  let S : Submodule ℂ B.Alg := LinearMap.ker (splittingVacuumCLM hs).toLinearMap
  have hS_closed : IsClosed (S : Set B.Alg) :=
    isClosed_eq (splittingVacuumCLM hs).continuous continuous_const
  have hle : B.Dir ≤ S := by
    refine hs.2.2.2.2.2.2.2.2 S hS_closed ?_ ?_ ?_
    · intro u hu
      have hu' : splittingVacuum hs u = 0 := hu
      have hc := kFold_conj hs.isCuntzTuple (splittingVacuum_coarseMap hs)
        (i := 0) (j := 0) (by omega) (by omega) u
      change splittingVacuum hs (s₁ * u * star s₁) = 0
      simpa [pairTuple, hu'] using hc
    · intro u hu
      have hu' : splittingVacuum hs u = 0 := hu
      have hc := kFold_conj hs.isCuntzTuple (splittingVacuum_coarseMap hs)
        (i := 1) (j := 1) (by omega) (by omega) u
      change splittingVacuum hs (s₂ * u * star s₂) = 0
      simpa [pairTuple, hu'] using hc
    · intro a
      have hc := kFold_conj hs.isCuntzTuple (splittingVacuum_coarseMap hs)
        (i := 0) (j := 1) (by omega) (by omega) a
      change splittingVacuum hs (s₁ * a * star s₂) = 0
      simpa [pairTuple] using hc
  exact hle hx

/-- `splittingVacuum hs` vanishes on `star '' B.Dir`. -/
theorem splittingVacuum_eq_zero_of_star_mem_dir (hs : B.IsRecursiveSplitting s₁ s₂)
    {x : B.Alg} (hx : star x ∈ B.Dir) :
    splittingVacuum hs x = 0 := by
  have h0 : splittingVacuum hs (star x) = 0 := splittingVacuum_eq_zero_of_mem_dir hs hx
  rw [posMap_star] at h0
  simpa using congrArg star h0

theorem flipAut_kAryIsom_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂)
    (m i : ℕ) (hi : i < 2 ^ m) :
    B.flipAut (kAryIsom 2 (pairTuple s₁ s₂) m i) =
      kAryIsom 2 (pairTuple s₁ s₂) m (2 ^ m - 1 - i) := by
  induction m generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [kAryIsom]
  | succ m ih =>
    have hpow : 0 < 2 ^ m := pow_pos (by norm_num) m
    have hpow1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    unfold kAryIsom
    by_cases hi' : i < 2 ^ m
    · have hdiv1 : i / 2 ^ m = 0 := Nat.div_eq_of_lt hi'
      have hmod1 : i % 2 ^ m = i := Nat.mod_eq_of_lt hi'
      have hdiv2 : (2 ^ (m + 1) - 1 - i) / 2 ^ m = 1 := by
        have h1 : 2 ^ (m + 1) - 1 - i = 2 ^ m * 1 + (2 ^ m - 1 - i) := by omega
        rw [h1, Nat.mul_add_div hpow, Nat.div_eq_of_lt (by omega : 2 ^ m - 1 - i < 2 ^ m), add_zero]
      have hmod2 : (2 ^ (m + 1) - 1 - i) % 2 ^ m = 2 ^ m - 1 - i := by
        have h1 : 2 ^ (m + 1) - 1 - i = 2 ^ m * 1 + (2 ^ m - 1 - i) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ m - 1 - i < 2 ^ m)]
      rw [hdiv1, hmod1, hdiv2, hmod2, map_mul, ih i hi']
      simp [pairTuple, hs.flipAut_left]
    · have hdiv1 : i / 2 ^ m = 1 := by
        have h1 : i = 2 ^ m * 1 + (i - 2 ^ m) := by omega
        rw [h1, Nat.mul_add_div hpow, Nat.div_eq_of_lt (by omega : i - 2 ^ m < 2 ^ m), add_zero]
      have hmod1 : i % 2 ^ m = i - 2 ^ m := by
        have h1 : i = 2 ^ m * 1 + (i - 2 ^ m) := by omega
        conv_lhs => rw [h1]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i - 2 ^ m < 2 ^ m)]
      have hlt2 : 2 ^ (m + 1) - 1 - i < 2 ^ m := by omega
      have hdiv2 : (2 ^ (m + 1) - 1 - i) / 2 ^ m = 0 := Nat.div_eq_of_lt hlt2
      have hmod2 : (2 ^ (m + 1) - 1 - i) % 2 ^ m = 2 ^ (m + 1) - 1 - i := Nat.mod_eq_of_lt hlt2
      have hidx : 2 ^ m - 1 - (i - 2 ^ m) = 2 ^ (m + 1) - 1 - i := by omega
      rw [hdiv1, hmod1, hdiv2, hmod2, map_mul, ih (i - 2 ^ m) (by omega), hidx]
      simp [pairTuple, hs.flipAut_right]

theorem flipAut_kAryProj_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂)
    (m i : ℕ) (hi : i < 2 ^ m) :
    B.flipAut (kAryProj 2 (pairTuple s₁ s₂) m i) =
      kAryProj 2 (pairTuple s₁ s₂) m (2 ^ m - 1 - i) := by
  rw [kAryProj, kAryProj, map_mul, map_star, flipAut_kAryIsom_pairTuple hs m i hi]

theorem signAut_kAryIsom_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m i : ℕ) :
    B.signAut (kAryIsom 2 (pairTuple s₁ s₂) m i) =
      (-1 : ℂ) ^ m • kAryIsom 2 (pairTuple s₁ s₂) m i := by
  induction m generalizing i with
  | zero => simp [kAryIsom]
  | succ m ih =>
    unfold kAryIsom
    have hsign_t : B.signAut (pairTuple s₁ s₂ (i / 2 ^ m)) = -pairTuple s₁ s₂ (i / 2 ^ m) := by
      unfold pairTuple
      split_ifs
      · exact hs.signAut_left
      · exact hs.signAut_right
    rw [map_mul, hsign_t, ih (i % 2 ^ m), neg_mul, mul_smul_comm, ← neg_smul, pow_succ,
      mul_neg_one]

theorem signAut_kAryProj_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) (m i : ℕ) :
    B.signAut (kAryProj 2 (pairTuple s₁ s₂) m i) = kAryProj 2 (pairTuple s₁ s₂) m i := by
  rw [kAryProj, map_mul, map_star, signAut_kAryIsom_pairTuple hs, star_smul, smul_mul_smul_comm]
  have hstar : star ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := by rw [star_pow, star_neg, star_one]
  rw [hstar, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

theorem flipAut_mem_kAryCore_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂)
    {a : B.Alg} (ha : a ∈ kAryCore 2 (pairTuple s₁ s₂)) :
    B.flipAut a ∈ kAryCore 2 (pairTuple s₁ s₂) := by
  let S : StarSubalgebra ℂ B.Alg :=
    { carrier := { u : B.Alg | B.flipAut u ∈ kAryCore 2 (pairTuple s₁ s₂) }
      mul_mem' := fun {x y} hx hy ↦ by
        change B.flipAut (x * y) ∈ kAryCore 2 (pairTuple s₁ s₂)
        rw [map_mul]
        exact mul_mem hx hy
      one_mem' := by
        change B.flipAut 1 ∈ kAryCore 2 (pairTuple s₁ s₂)
        rw [map_one]
        exact one_mem _
      add_mem' := fun {x y} hx hy ↦ by
        change B.flipAut (x + y) ∈ kAryCore 2 (pairTuple s₁ s₂)
        rw [map_add]
        exact add_mem hx hy
      zero_mem' := by
        change B.flipAut 0 ∈ kAryCore 2 (pairTuple s₁ s₂)
        rw [map_zero]
        exact zero_mem _
      algebraMap_mem' := fun c ↦ by
        change B.flipAut (algebraMap ℂ B.Alg c) ∈ kAryCore 2 (pairTuple s₁ s₂)
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
        exact (kAryCore 2 (pairTuple s₁ s₂)).algebraMap_mem c
      star_mem' := fun {x} hx ↦ by
        change B.flipAut (star x) ∈ kAryCore 2 (pairTuple s₁ s₂)
        rw [map_star]
        exact star_mem hx }
  have hS_closed : IsClosed (S : Set B.Alg) :=
    (kAryCore_closed 2 (pairTuple s₁ s₂)).preimage B.flipAut_isometry.continuous
  have hadj : StarAlgebra.adjoin ℂ
      { u : B.Alg | ∃ m i j : ℕ, i < 2 ^ m ∧ j < 2 ^ m ∧
          u = kAryIsom 2 (pairTuple s₁ s₂) m i * star (kAryIsom 2 (pairTuple s₁ s₂) m j) } ≤ S := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro u ⟨m, i, j, hi, hj, rfl⟩
    change B.flipAut (kAryIsom 2 (pairTuple s₁ s₂) m i *
      star (kAryIsom 2 (pairTuple s₁ s₂) m j)) ∈ kAryCore 2 (pairTuple s₁ s₂)
    rw [map_mul, map_star, flipAut_kAryIsom_pairTuple hs m i hi,
      flipAut_kAryIsom_pairTuple hs m j hj]
    exact kAryUnit_mem_kAryCore 2 (pairTuple s₁ s₂) m (2 ^ m - 1 - i) (2 ^ m - 1 - j)
      (by omega) (by omega)
  exact StarSubalgebra.topologicalClosure_minimal hadj hS_closed ha

theorem signAut_eq_self_of_mem_kAryCore_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂)
    {a : B.Alg} (ha : a ∈ kAryCore 2 (pairTuple s₁ s₂)) :
    B.signAut a = a := by
  let S : StarSubalgebra ℂ B.Alg :=
    { carrier := { u : B.Alg | B.signAut u = u }
      mul_mem' := fun {x y} hx hy ↦ by change B.signAut (x * y) = x * y; rw [map_mul, hx, hy]
      one_mem' := map_one B.signAut
      add_mem' := fun {x y} hx hy ↦ by change B.signAut (x + y) = x + y; rw [map_add, hx, hy]
      zero_mem' := map_zero B.signAut
      algebraMap_mem' := fun c ↦ by
        change B.signAut (algebraMap ℂ B.Alg c) = algebraMap ℂ B.Alg c
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      star_mem' := fun {x} hx ↦ by change B.signAut (star x) = star x; rw [map_star, hx] }
  have hS_closed : IsClosed (S : Set B.Alg) :=
    isClosed_eq B.signAut_isometry.continuous continuous_id
  have hadj : StarAlgebra.adjoin ℂ
      { u : B.Alg | ∃ m i j : ℕ, i < 2 ^ m ∧ j < 2 ^ m ∧
          u = kAryIsom 2 (pairTuple s₁ s₂) m i * star (kAryIsom 2 (pairTuple s₁ s₂) m j) } ≤ S := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro u ⟨m, i, j, _, _, rfl⟩
    change B.signAut (kAryIsom 2 (pairTuple s₁ s₂) m i *
      star (kAryIsom 2 (pairTuple s₁ s₂) m j)) =
      kAryIsom 2 (pairTuple s₁ s₂) m i * star (kAryIsom 2 (pairTuple s₁ s₂) m j)
    rw [map_mul, map_star, signAut_kAryIsom_pairTuple hs, signAut_kAryIsom_pairTuple hs,
      star_smul, smul_mul_smul_comm]
    have hstar : star ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := by rw [star_pow, star_neg, star_one]
    rw [hstar, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  exact StarSubalgebra.topologicalClosure_minimal hadj hS_closed ha

theorem isRecursiveKSplitting_pairTuple (hs : B.IsRecursiveSplitting s₁ s₂) :
    B.IsRecursiveKSplitting 2 (pairTuple s₁ s₂) := by
  refine ⟨hs.isCuntzTuple, ?_⟩
  intro x
  rw [hs.mem_dir_iff]
  constructor
  · rintro ⟨h1, h2, h21⟩
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hji ↦ ?_⟩
    · interval_cases i
      · simpa [pairTuple] using h1
      · simpa [pairTuple] using h2
    · have hi1 : i = 1 := by omega
      have hj0 : j = 0 := by omega
      subst hi1; subst hj0
      simpa [pairTuple] using h21
  · rintro ⟨hd, hl⟩
    exact ⟨by simpa [pairTuple] using hd 0 (by omega),
      by simpa [pairTuple] using hd 1 (by omega),
      by simpa [pairTuple] using hl 1 (by omega) 0 (by omega) (by omega)⟩

/-- No normalized state is simultaneously invariant under `2`-fold equal-weight coarse-graining
and a nested `k`-fold equal-weight coarse-graining for `k ≥ 3`, resolving the `log 2` vs `log k`
tension by showing equal-weight KMS states depend on the splitting multiplicity. -/
theorem not_exists_common_equal_weight_state_of_splitting
    (hs : B.IsRecursiveSplitting s₁ s₂) (k : ℕ) (hk : 3 ≤ k) :
    ∃ t : ℕ → B.Alg, B.IsRecursiveKSplitting k t ∧
      ¬ ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧
        (∀ x : B.Alg, ω (kFoldCoarseMap 2 (pairTuple s₁ s₂) x) = ω x) ∧
        (∀ x : B.Alg, ω (kFoldCoarseMap k t x) = ω x) := by
  have hbuild : ∀ m : ℕ, ∃ t : ℕ → B.Alg,
      B.IsRecursiveKSplitting (2 + m) t ∧ t 0 = s₁ := by
    intro m
    induction m with
    | zero =>
      exact ⟨pairTuple s₁ s₂, isRecursiveKSplitting_pairTuple hs, by simp [pairTuple]⟩
    | succ m ih =>
      rcases ih with ⟨t, ht, ht0⟩
      let n : ℕ := 2 + m
      have hsplit : IsDirKSplitting B.Dir (n + 2 - 1)
          (refineTuple (n - 1) 2 t (pairTuple s₁ s₂)) :=
        IsDirKSplitting.refine_at (D := B.Dir) ht (by omega) (isRecursiveKSplitting_pairTuple hs)
      have hlen : n + 2 - 1 = 2 + (m + 1) := by omega
      rw [hlen] at hsplit
      refine ⟨refineTuple (n - 1) 2 t (pairTuple s₁ s₂), hsplit, ?_⟩
      have h0 : 0 < n - 1 := by omega
      simp [refineTuple, h0, ht0]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rcases hbuild m with ⟨t, ht, ht0⟩
  refine ⟨t, ht, ?_⟩
  rintro ⟨ω, hω1, hinv2, hinvk⟩
  have h2 : ω (s₁ * star s₁) = (2 : ℂ)⁻¹ := by
    simpa [pairTuple] using (kFold_conj hs.isCuntzTuple hinv2 (i := 0) (j := 0)
      (by omega) (by omega) 1).trans (by simp [hω1])
  have hk_val : ω (s₁ * star s₁) = ((2 + m : ℕ) : ℂ)⁻¹ := by
    have hc := kFold_conj ht.1 hinvk (i := 0) (j := 0) (by omega) (by omega) 1
    rw [ht0, mul_one, hω1, ite_eq_left rfl, mul_one] at hc
    exact hc
  rw [h2] at hk_val
  have heq_c : (2 : ℂ) = ((2 + m : ℕ) : ℂ) := inv_injective hk_val
  have heq_n : 2 = 2 + m := by exact_mod_cast heq_c
  omega

/-- An explicit Thompson-group inner automorphism preserving `B.Dir`, `B.flipAut`, and `B.signAut`
fails to preserve `splittingVacuum hs`, proving that absolute `2⁻ᵏ` weights are splitting-gauge
artifacts rather than invariants of `B` alone. -/
theorem exists_axiom_preserving_aut_not_preserving_splittingVacuum
    (hs : B.IsRecursiveSplitting s₁ s₂) :
    ∃ Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg,
      (∀ x : B.Alg, Φ x ∈ B.Dir ↔ x ∈ B.Dir) ∧
      (∀ x : B.Alg, Φ (B.flipAut x) = B.flipAut (Φ x)) ∧
      (∀ x : B.Alg, Φ (B.signAut x) = B.signAut (Φ x)) ∧
      ∃ P : B.Alg, IsProjection P ∧
        splittingVacuum hs (Φ P) ≠ splittingVacuum hs P := by
  let V : ℕ → ℕ → B.Alg := kAryIsom 2 (pairTuple s₁ s₂)
  let t4 : ℕ → B.Alg := V 2
  have ht2 : IsDirKSplitting B.Dir 2 (pairTuple s₁ s₂) := isRecursiveKSplitting_pairTuple hs
  have ht4 : IsDirKSplitting B.Dir 4 t4 := by
    simpa [t4, V] using IsDirKSplitting.kAryIsom_splitting ht2 (m := 2) (by omega)
  let D₁ : ℕ → B.Alg := refineTuple 3 4 t4 t4
  have hD₁ : IsDirKSplitting B.Dir 7 D₁ := by
    simpa [D₁] using IsDirKSplitting.refine_at ht4 (p := 3) (by omega) ht4
  let D : ℕ → B.Alg := refineTuple 0 4 D₁ t4
  have hD : IsDirKSplitting B.Dir 10 D := by
    simpa [D] using IsDirKSplitting.refine_at hD₁ (p := 0) (by omega) ht4
  let E₁ : ℕ → B.Alg := refineTuple 2 4 t4 t4
  have hE₁ : IsDirKSplitting B.Dir 7 E₁ := by
    simpa [E₁] using IsDirKSplitting.refine_at ht4 (p := 2) (by omega) ht4
  let E : ℕ → B.Alg := refineTuple 1 4 E₁ t4
  have hE : IsDirKSplitting B.Dir 10 E := by
    simpa [E] using IsDirKSplitting.refine_at hE₁ (p := 1) (by omega) ht4
  have hflip_t4 : ∀ j < 4, B.flipAut (t4 j) = t4 (3 - j) := fun j hj ↦ by
    simpa [t4, V] using flipAut_kAryIsom_pairTuple hs 2 j hj
  have hsign_t4 : ∀ j : ℕ, B.signAut (t4 j) = t4 j := fun j ↦ by
    have h := signAut_kAryIsom_pairTuple hs 2 j
    simpa [t4, V] using h
  have hflip_D : ∀ r < 10, B.flipAut (D r) = D (9 - r) := by
    intro r hr
    interval_cases r <;>
      simp [D, D₁, refineTuple, map_mul, hflip_t4 0 (by omega), hflip_t4 1 (by omega),
        hflip_t4 2 (by omega), hflip_t4 3 (by omega)]
  have hflip_E : ∀ r < 10, B.flipAut (E r) = E (9 - r) := by
    intro r hr
    interval_cases r <;>
      simp [E, E₁, refineTuple, map_mul, hflip_t4 0 (by omega), hflip_t4 1 (by omega),
        hflip_t4 2 (by omega), hflip_t4 3 (by omega)]
  have hsign_D : ∀ r < 10, B.signAut (D r) = D r := by
    intro r hr
    interval_cases r <;> simp [D, D₁, refineTuple, map_mul, hsign_t4]
  have hsign_E : ∀ r < 10, B.signAut (E r) = E r := by
    intro r hr
    interval_cases r <;> simp [E, E₁, refineTuple, map_mul, hsign_t4]
  let U : B.Alg := ∑ r ∈ Finset.range 10, E r * star (D r)
  have hU_props := IsDirKSplitting.intertwining_unitary hD hE
  rcases hU_props with ⟨hU_left, hU_right, hUD, _, hU_dir⟩
  have hflip_U : B.flipAut U = U := by
    change B.flipAut (∑ r ∈ Finset.range 10, E r * star (D r)) =
      ∑ r ∈ Finset.range 10, E r * star (D r)
    rw [map_sum]
    have hterm : ∀ r ∈ Finset.range 10,
        B.flipAut (E r * star (D r)) = E (9 - r) * star (D (9 - r)) := by
      intro r hr
      have hr' := Finset.mem_range.mp hr
      rw [map_mul, map_star, hflip_E r hr', hflip_D r hr']
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_nbij (fun r ↦ 9 - r) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have := Finset.mem_range.mp hr₁
      have := Finset.mem_range.mp hr₂
      omega
    · intro s hs
      have hs' := Finset.mem_range.mp hs
      exact ⟨9 - s, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro r _
      rfl
  have hsign_U : B.signAut U = U := by
    change B.signAut (∑ r ∈ Finset.range 10, E r * star (D r)) =
      ∑ r ∈ Finset.range 10, E r * star (D r)
    rw [map_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [map_mul, map_star, hsign_E r hr', hsign_D r hr']
  let Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg := innerStarAlgEquiv hU_left hU_right
  refine ⟨Φ, hU_dir, ?_, ?_, D 0 * star (D 0), ?_, ?_⟩
  · intro x
    change U * B.flipAut x * star U = B.flipAut (U * x * star U)
    rw [map_mul, map_mul, map_star, hflip_U]
  · intro x
    change U * B.signAut x * star U = B.signAut (U * x * star U)
    rw [map_mul, map_mul, map_star, hsign_U]
  · refine ⟨?_, ?_⟩
    · calc
        (D 0 * star (D 0)) * (D 0 * star (D 0))
          = D 0 * (star (D 0) * D 0) * star (D 0) := by simp only [mul_assoc]
        _ = D 0 * star (D 0) := by rw [hD.1.1 0 (by omega), mul_one]
    · change star (D 0 * star (D 0)) = D 0 * star (D 0)
      rw [star_mul, star_star]
  · have hΦP : Φ (D 0 * star (D 0)) = E 0 * star (E 0) := by
      change U * (D 0 * star (D 0)) * star U = E 0 * star (E 0)
      have hst : star (D 0) * star U = star (E 0) := by
        have h := congrArg star (hUD 0 (by omega))
        rw [star_mul] at h
        exact h
      calc
        U * (D 0 * star (D 0)) * star U = (U * D 0) * (star (D 0) * star U) := by
          simp only [mul_assoc]
        _ = E 0 * star (E 0) := by rw [hUD 0 (by omega), hst]
    have hE0 : E 0 = t4 0 := by simp [E, E₁, refineTuple]
    have hD0 : D 0 = t4 0 * t4 0 := by simp [D, D₁, refineTuple]
    have hwE : splittingVacuum hs (E 0 * star (E 0)) = ((2 : ℂ) ^ 2)⁻¹ := by
      rw [hE0]
      have h := kFold_kAryProj hs.isCuntzTuple (splittingVacuum_one hs)
        (splittingVacuum_coarseMap hs) 2 0 (by omega)
      simpa [t4, V, kAryProj] using h
    have hwD : splittingVacuum hs (D 0 * star (D 0)) = ((2 : ℂ) ^ 2)⁻¹ * ((2 : ℂ) ^ 2)⁻¹ := by
      rw [hD0, star_mul]
      calc
        splittingVacuum hs (t4 0 * t4 0 * (star (t4 0) * star (t4 0)))
          = splittingVacuum hs (t4 0 * (t4 0 * (star (t4 0) * star (t4 0)))) := by rw [mul_assoc]
        _ = ((2 : ℂ) ^ 2)⁻¹ *
              splittingVacuum hs ((t4 0 * (star (t4 0) * star (t4 0))) * t4 0) := by
              have h := kFold_kms_kAryIsom hs.isCuntzTuple (splittingVacuum_coarseMap hs)
                2 0 (by omega) (t4 0 * (star (t4 0) * star (t4 0)))
              simpa [t4, V] using h
        _ = ((2 : ℂ) ^ 2)⁻¹ * splittingVacuum hs (t4 0 * star (t4 0)) := by
              have hred : t4 0 * (star (t4 0) * star (t4 0)) * t4 0 = t4 0 * star (t4 0) := by
                calc
                  t4 0 * (star (t4 0) * star (t4 0)) * t4 0
                    = t4 0 * star (t4 0) * (star (t4 0) * t4 0) := by simp only [mul_assoc]
                  _ = t4 0 * star (t4 0) := by rw [ht4.1.1 0 (by omega), mul_one]
              rw [hred]
        _ = ((2 : ℂ) ^ 2)⁻¹ * ((2 : ℂ) ^ 2)⁻¹ := by rw [← hE0, hwE]
    rw [hΦP, hwE, hwD]
    norm_num

end SplittingVacuum

/-- No normalized state on `B` is simultaneously invariant under `2`-fold and `k`-fold
equal-weight coarse-graining (`k ≥ 3`). -/
theorem not_exists_common_equal_weight_state (k : ℕ) (hk : 3 ≤ k) :
    ∃ s₁ s₂ : B.Alg, B.IsRecursiveSplitting s₁ s₂ ∧
      ∃ t : ℕ → B.Alg, B.IsRecursiveKSplitting k t ∧
        ¬ ∃ ω : B.Alg →ₚ[ℂ] ℂ, ω 1 = 1 ∧
          (∀ x : B.Alg, ω (kFoldCoarseMap 2 (pairTuple s₁ s₂) x) = ω x) ∧
          (∀ x : B.Alg, ω (kFoldCoarseMap k t x) = ω x) := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  rcases not_exists_common_equal_weight_state_of_splitting hs k hk with ⟨t, ht, hno⟩
  exact ⟨s₁, s₂, hs, t, ht, hno⟩

/-- For every `BoundedSystem` `B`, there is an automorphism preserving all structure of `B`
(`B.Dir`, `B.flipAut`, `B.signAut`) that shifts the weight of a projection under a splitting
vacuum state. -/
theorem exists_splitting_with_gauge_shifted_vacuum :
    ∃ s₁ s₂ : B.Alg, ∃ hs : B.IsRecursiveSplitting s₁ s₂,
      ∃ Φ : B.Alg ≃⋆ₐ[ℂ] B.Alg,
        (∀ x : B.Alg, Φ x ∈ B.Dir ↔ x ∈ B.Dir) ∧
        (∀ x : B.Alg, Φ (B.flipAut x) = B.flipAut (Φ x)) ∧
        (∀ x : B.Alg, Φ (B.signAut x) = B.signAut (Φ x)) ∧
        ∃ P : B.Alg, IsProjection P ∧
          splittingVacuum hs (Φ P) ≠ splittingVacuum hs P := by
  rcases B.exists_recursiveSplitting with ⟨s₁, s₂, hs⟩
  exact ⟨s₁, s₂, hs, exists_axiom_preserving_aut_not_preserving_splittingVacuum hs⟩

end BoundedSystem
