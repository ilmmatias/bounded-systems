module

public import BoundedSystem.System
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
This module constructs the C⋆-algebraic witness `cuntzModel : BoundedSystem.{0}` by realizing the
Cuntz algebra `O₂ = C*(S₁, S₂)` on `ℓ²(CuntzIdx)` and proves categoricity:

- 2-cycle tail index space `CuntzIdx` with disjoint prepend injections `cuntzPrepend`, involutive
  bit-flip `cuntzFlip`, and alternating parity `cuntzDepth`.
- Spatial Cuntz isometries `cuntzS1`, `cuntzS2` on `CuntzHilb = lp (fun _ : CuntzIdx ↦ ℂ) 2`
  generating the C⋆-subalgebra `CuntzAlg`, together with the least recursive directed submodule
  `cuntzDir` satisfying `cuntz_gen`.
- Every `BoundedSystem` is `*-algebra`-isomorphic to `cuntzModel` via an isomorphism matching `Dir`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace BoundedSystem

/-- Minimal-prefix index space for the 2-cycle permutative representation of `O₂`. -/
abbrev CuntzIdx := { p : List Bool × Bool // p.1.getLast? ≠ some (!p.2) }

/-- Basepoint `([], false)` fixed by the 2-step cycle `cuntzPrepend false ∘ cuntzPrepend true`. -/
def cuntzRoot : CuntzIdx :=
  ⟨([], false), by simp⟩

/-- First bit of a 2-cycle tail index. -/
def cuntzHead (y : CuntzIdx) : Bool :=
  match y.1.1 with
  | a :: _ => a
  | [] => y.1.2

/-- Drop the leading bit of a 2-cycle tail index. -/
def cuntzTail (y : CuntzIdx) : CuntzIdx :=
  match hw : y.1.1 with
  | _ :: u =>
    ⟨(u, y.1.2), by
      cases u with
      | nil => simp
      | cons c cs =>
        have h := y.2
        rw [hw] at h
        simpa [List.getLast?_cons_cons] using h⟩
  | [] => ⟨([], !y.1.2), by simp⟩

/-- Prepend a bit `a` to a 2-cycle tail index, reducing `(!b) :: ([], b)` to `([], !b)`. -/
def cuntzPrepend (a : Bool) (y : CuntzIdx) : CuntzIdx :=
  if h : y.1.1 = [] ∧ a = !y.1.2 then
    ⟨([], !y.1.2), by simp⟩
  else
    ⟨(a :: y.1.1, y.1.2), by
      cases hw : y.1.1 with
      | nil =>
        simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
        intro ha
        exact h ⟨hw, ha⟩
      | cons c cs =>
        have hy := y.2
        rw [hw] at hy
        simpa [List.getLast?_cons_cons] using hy⟩

/-- Bitwise complement involution on `CuntzIdx`. -/
def cuntzFlip (y : CuntzIdx) : CuntzIdx :=
  ⟨(y.1.1.map (!·), !y.1.2), by
    have hy := y.2
    rw [List.getLast?_map, Bool.not_not]
    intro h
    cases hlast : y.1.1.getLast? with
    | none => simp [hlast] at h
    | some c =>
      rw [hlast] at h hy
      simp only [Option.map_some, Option.some.injEq] at h
      have hc : c = !y.1.2 := by cases c <;> cases y.1.2 <;> simp_all
      exact hy (congrArg some hc)⟩

/-- Alternating parity `depth mod 2` along the 2-cycle tail space. -/
def cuntzDepth (y : CuntzIdx) : Bool :=
  xor (y.1.1.length % 2 == 1) y.1.2

theorem cuntzHead_prepend (a : Bool) (y : CuntzIdx) :
    cuntzHead (cuntzPrepend a y) = a := by
  unfold cuntzPrepend cuntzHead
  split_ifs with h
  · exact h.2.symm
  · rfl

theorem cuntzTail_prepend (a : Bool) (y : CuntzIdx) :
    cuntzTail (cuntzPrepend a y) = y := by
  rcases y with ⟨⟨w, b⟩, hy⟩
  apply Subtype.ext
  unfold cuntzPrepend
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp [cuntzTail]
  · simp [cuntzTail]

theorem cuntzPrepend_head_tail (y : CuntzIdx) :
    cuntzPrepend (cuntzHead y) (cuntzTail y) = y := by
  rcases y with ⟨⟨w, b⟩, hy⟩
  apply Subtype.ext
  cases w with
  | nil =>
    simp [cuntzHead, cuntzTail, cuntzPrepend]
  | cons a u =>
    cases u with
    | nil =>
      have hne : a ≠ !b := by
        simpa using hy
      simp [cuntzHead, cuntzTail, cuntzPrepend, hne]
    | cons c cs =>
      simp [cuntzHead, cuntzTail, cuntzPrepend]

theorem cuntzPrepend_injective (a : Bool) : Function.Injective (cuntzPrepend a) :=
  Function.LeftInverse.injective (cuntzTail_prepend a)

theorem cuntzPrepend_ne {a b : Bool} (hab : a ≠ b) (y z : CuntzIdx) :
    cuntzPrepend a y ≠ cuntzPrepend b z := by
  intro heq
  have hh := congrArg cuntzHead heq
  rw [cuntzHead_prepend, cuntzHead_prepend] at hh
  exact hab hh

theorem cuntzFlip_involutive (y : CuntzIdx) : cuntzFlip (cuntzFlip y) = y := by
  rcases y with ⟨⟨w, b⟩, hy⟩
  apply Subtype.ext
  simp [cuntzFlip, List.map_map, Function.comp_def]

theorem cuntzFlip_injective : Function.Injective cuntzFlip :=
  Function.LeftInverse.injective cuntzFlip_involutive

theorem cuntzFlip_prepend (a : Bool) (y : CuntzIdx) :
    cuntzFlip (cuntzPrepend a y) = cuntzPrepend (!a) (cuntzFlip y) := by
  rcases y with ⟨⟨w, b⟩, hy⟩
  apply Subtype.ext
  cases w with
  | nil =>
    cases a <;> cases b <;> simp [cuntzFlip, cuntzPrepend]
  | cons c cs =>
    simp [cuntzFlip, cuntzPrepend]

theorem cuntzDepth_prepend (a : Bool) (y : CuntzIdx) :
    cuntzDepth (cuntzPrepend a y) = !cuntzDepth y := by
  rcases y with ⟨⟨w, b⟩, hy⟩
  cases w with
  | nil =>
    cases a <;> cases b <;> simp [cuntzDepth, cuntzPrepend]
  | cons c cs =>
    simp only [cuntzDepth, cuntzPrepend, reduceCtorEq, false_and, ↓reduceDIte, List.length_cons]
    have hmod : ((cs.length + 1 + 1) % 2 == 1) = !((cs.length + 1) % 2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one cs.length with h | h
      · have h1 : (cs.length + 1 + 1) % 2 = 0 := by omega
        have h2 : (cs.length + 1) % 2 = 1 := by omega
        rw [h1, h2]; rfl
      · have h1 : (cs.length + 1 + 1) % 2 = 1 := by omega
        have h2 : (cs.length + 1) % 2 = 0 := by omega
        rw [h1, h2]; rfl
    rw [hmod]
    cases (cs.length + 1) % 2 == 1 <;> cases b <;> rfl

theorem cuntzDepth_flip (y : CuntzIdx) : cuntzDepth (cuntzFlip y) = !cuntzDepth y := by
  rcases y with ⟨⟨w, b⟩, hy⟩
  simp only [cuntzDepth, cuntzFlip, List.length_map]
  cases w.length % 2 == 1 <;> cases b <;> rfl

/-- Action of a finite binary word `w` on `CuntzIdx` by repeated prepending. -/
def cuntzWord (w : List Bool) (y : CuntzIdx) : CuntzIdx :=
  w.foldr cuntzPrepend y

theorem cuntzWord_root_surj (y : CuntzIdx) : ∃ w : List Bool, cuntzWord w cuntzRoot = y := by
  rcases y with ⟨⟨w, b⟩, hy⟩
  induction w with
  | nil =>
    cases b with
    | false => exact ⟨[], rfl⟩
    | true =>
      refine ⟨[true], ?_⟩
      apply Subtype.ext
      simp [cuntzWord, cuntzRoot, cuntzPrepend]
  | cons a u ih =>
    have hu : u.getLast? ≠ some (!b) := by
      cases u with
      | nil => simp
      | cons c cs => simpa [List.getLast?_cons_cons] using hy
    rcases ih hu with ⟨ws, hws⟩
    refine ⟨a :: ws, ?_⟩
    change cuntzPrepend a (cuntzWord ws cuntzRoot) = ⟨(a :: u, b), hy⟩
    rw [hws]
    apply Subtype.ext
    cases u with
    | nil =>
      have hne : a ≠ !b := by simpa using hy
      simp [cuntzPrepend, hne]
    | cons c cs =>
      simp [cuntzPrepend]

/-- The 2-step cycle `cuntzPrepend false ∘ cuntzPrepend true` fixes `cuntzRoot` and increases the
prefix length by `2` on every other index. -/
theorem cuntzCycle_root :
    cuntzPrepend false (cuntzPrepend true cuntzRoot) = cuntzRoot := by
  apply Subtype.ext
  simp [cuntzRoot, cuntzPrepend]

theorem cuntzCycle_length (y : CuntzIdx) (hy : y ≠ cuntzRoot) :
    (cuntzPrepend false (cuntzPrepend true y)).1.1.length = y.1.1.length + 2 := by
  rcases y with ⟨⟨w, b⟩, hval⟩
  cases w with
  | nil =>
    cases b with
    | false => exact absurd (Subtype.ext rfl) hy
    | true => simp [cuntzPrepend]
  | cons a u =>
    simp [cuntzPrepend]

theorem cuntzCycle_iter_length (y : CuntzIdx) (hy : y ≠ cuntzRoot) (k : ℕ) :
    ((fun z ↦ cuntzPrepend false (cuntzPrepend true z))^[k] y).1.1.length =
      y.1.1.length + 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hne : (fun z ↦ cuntzPrepend false (cuntzPrepend true z))^[k] y ≠ cuntzRoot := by
      intro heq
      have hlen := congrArg (fun z : CuntzIdx ↦ z.1.1.length) heq
      rw [ih] at hlen
      cases k with
      | zero => exact hy (by simpa using heq)
      | succ k => simp [cuntzRoot] at hlen
    rw [cuntzCycle_length _ hne, ih]
    omega

/-- Separable Hilbert space `ℓ²(CuntzIdx)` carrying the permutative `O₂` representation. -/
noncomputable abbrev CuntzHilb := lp (fun _ : CuntzIdx ↦ ℂ) 2

/-- Bounded operators on `CuntzHilb`. -/
noncomputable abbrev CuntzOp := CuntzHilb →L[ℂ] CuntzHilb

/-- Orthonormal basis vector `e_y ∈ ℓ²(CuntzIdx)`. -/
noncomputable def cuntzBasis (y : CuntzIdx) : CuntzHilb :=
  lp.single 2 y (1 : ℂ)

theorem cuntzBasis_apply (y z : CuntzIdx) :
    cuntzBasis y z = if z = y then 1 else 0 := by
  rw [cuntzBasis, lp.coeFn_single]
  by_cases h : z = y
  · subst h; simp
  · simp [h]

theorem inner_cuntzBasis_left (y : CuntzIdx) (v : CuntzHilb) :
    ⟪cuntzBasis y, v⟫_ℂ = v y := by
  rw [cuntzBasis, lp.inner_single_left]
  simp

theorem inner_cuntzBasis_right (v : CuntzHilb) (y : CuntzIdx) :
    ⟪v, cuntzBasis y⟫_ℂ = star (v y) := by
  rw [cuntzBasis, lp.inner_single_right]
  simp

theorem inner_cuntzBasis (y z : CuntzIdx) :
    ⟪cuntzBasis y, cuntzBasis z⟫_ℂ = if y = z then 1 else 0 := by
  rw [inner_cuntzBasis_left, cuntzBasis_apply, eq_comm]

theorem hasSum_cuntzBasis_repr (v : CuntzHilb) :
    HasSum (fun y : CuntzIdx ↦ v y • cuntzBasis y) v := by
  have hV : OrthogonalFamily ℂ (fun _ : CuntzIdx ↦ ℂ)
      (fun y : CuntzIdx ↦
        ({ toFun := fun c ↦ lp.single 2 y c
           map_add' := fun a b ↦ by simp [lp.single_add]
           map_smul' := fun c a ↦ by
             simp only [RingHom.id_apply]
             rw [lp.single_smul]
           norm_map' := fun c ↦ by simp [lp.norm_single] } : ℂ →ₗᵢ[ℂ] CuntzHilb)) := by
    intro y z hyz a b
    dsimp only [LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hyz, inner_zero_right]
  have hsum : HasSum (fun y : CuntzIdx ↦ lp.single 2 y (v y))
      (∑' y : CuntzIdx, lp.single 2 y (v y)) := by
    simpa only [LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] using
      (hV.summable_of_lp v).hasSum
  have heq_tsum : (∑' y : CuntzIdx, lp.single 2 y (v y)) = v := by
    ext z
    have hhz := hsum.map (innerSL ℂ (cuntzBasis z)) (innerSL ℂ (cuntzBasis z)).continuous
    have hhz' : HasSum (fun y : CuntzIdx ↦ (lp.single 2 y (v y)) z)
        ((∑' y : CuntzIdx, lp.single 2 y (v y)) z) := by
      simpa only [Function.comp_def, innerSL_apply_apply, inner_cuntzBasis_left] using hhz
    have hsingle : HasSum (fun y : CuntzIdx ↦ (lp.single 2 y (v y)) z) (v z) := by
      refine (hasSum_ite_eq z (v z)).congr_fun fun y ↦ ?_
      rw [lp.coeFn_single]
      by_cases hyz : y = z
      · subst hyz; simp
      · simp [hyz]
    exact hhz'.unique hsingle
  have hterm : (fun y : CuntzIdx ↦ lp.single 2 y (v y)) = fun y ↦ v y • cuntzBasis y := by
    funext y
    rw [cuntzBasis, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [heq_tsum, hterm] at hsum
  exact hsum

/-- Extensionality on `CuntzOp` via action on the orthonormal basis `cuntzBasis`. -/
theorem cuntzOp_ext_basis {A B : CuntzOp}
    (h : ∀ y : CuntzIdx, A (cuntzBasis y) = B (cuntzBasis y)) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  have hv := hasSum_cuntzBasis_repr v
  have hA := hv.map A A.continuous
  have hB := hv.map B B.continuous
  have hA' : HasSum (fun y : CuntzIdx ↦ B (v y • cuntzBasis y)) (A v) :=
    hA.congr_fun fun y ↦ by simp only [Function.comp_apply, map_smul, h y]
  have hB' : HasSum (fun y : CuntzIdx ↦ B (v y • cuntzBasis y)) (B v) :=
    hB.congr_fun fun _ ↦ rfl
  exact hA'.unique hB'

/-- Construct a linear isometry on `CuntzHilb` from an injective map `f` and unit phase `σ`. -/
noncomputable def mkCuntzShiftOp (f : CuntzIdx → CuntzIdx) (hf : Function.Injective f)
    (σ : CuntzIdx → ℂ) (hσ : ∀ y, ‖σ y‖ = 1) : CuntzOp :=
  let V : ∀ y : CuntzIdx, ℂ →ₗᵢ[ℂ] CuntzHilb := fun y ↦
    { toFun := fun c ↦ lp.single 2 (f y) (σ y * c)
      map_add' := fun a b ↦ by simp [mul_add, lp.single_add]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← mul_assoc, mul_comm (σ y) c, mul_assoc, ← smul_eq_mul, lp.single_smul]
      norm_map' := fun c ↦ by simp [lp.norm_single, hσ y] }
  have hV : OrthogonalFamily ℂ (fun _ : CuntzIdx ↦ ℂ) V := by
    intro y z hyz a b
    dsimp only [V, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne (hf.ne hyz), inner_zero_right]
  hV.linearIsometry.toContinuousLinearMap

theorem mkCuntzShiftOp_basis (f : CuntzIdx → CuntzIdx) (hf : Function.Injective f)
    (σ : CuntzIdx → ℂ) (hσ : ∀ y, ‖σ y‖ = 1) (y : CuntzIdx) :
    mkCuntzShiftOp f hf σ hσ (cuntzBasis y) = σ y • cuntzBasis (f y) := by
  unfold mkCuntzShiftOp
  dsimp only [LinearIsometry.coe_toContinuousLinearMap, OrthogonalFamily.linearIsometry_apply,
    LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [tsum_eq_single y]
  · rw [cuntzBasis_apply, ite_eq_left rfl, mul_one, cuntzBasis, ← lp.single_smul, smul_eq_mul,
      mul_one]
  · intro z hz
    rw [cuntzBasis_apply, ite_eq_right hz, mul_zero, lp.single_zero]

/-- First spatial Cuntz isometry `S₁ e_y = e_{false :: y}` on `CuntzHilb`. -/
noncomputable def cuntzS1 : CuntzOp :=
  mkCuntzShiftOp (cuntzPrepend false) (cuntzPrepend_injective false) (fun _ ↦ 1) (fun _ ↦ norm_one)

/-- Second spatial Cuntz isometry `S₂ e_y = e_{true :: y}` on `CuntzHilb`. -/
noncomputable def cuntzS2 : CuntzOp :=
  mkCuntzShiftOp (cuntzPrepend true) (cuntzPrepend_injective true) (fun _ ↦ 1) (fun _ ↦ norm_one)

/-- Spatial causal-reversal unitary `J e_y = e_{cuntzFlip y}` on `CuntzHilb`. -/
noncomputable def cuntzJ : CuntzOp :=
  mkCuntzShiftOp cuntzFlip cuntzFlip_injective (fun _ ↦ 1) (fun _ ↦ norm_one)

/-- Spatial flux-parity unitary `K e_y = (-1)^{depth y} • e_y` on `CuntzHilb`. -/
noncomputable def cuntzK : CuntzOp :=
  mkCuntzShiftOp id Function.injective_id (fun y ↦ if cuntzDepth y then -1 else 1) (fun y ↦ by
    cases cuntzDepth y <;> simp)

theorem cuntzS1_basis (y : CuntzIdx) :
    cuntzS1 (cuntzBasis y) = cuntzBasis (cuntzPrepend false y) := by
  simpa only [cuntzS1, one_smul] using mkCuntzShiftOp_basis (cuntzPrepend false)
    (cuntzPrepend_injective false) (fun _ ↦ 1) (fun _ ↦ norm_one) y

theorem cuntzS2_basis (y : CuntzIdx) :
    cuntzS2 (cuntzBasis y) = cuntzBasis (cuntzPrepend true y) := by
  simpa only [cuntzS2, one_smul] using mkCuntzShiftOp_basis (cuntzPrepend true)
    (cuntzPrepend_injective true) (fun _ ↦ 1) (fun _ ↦ norm_one) y

theorem cuntzJ_basis (y : CuntzIdx) :
    cuntzJ (cuntzBasis y) = cuntzBasis (cuntzFlip y) := by
  simpa only [cuntzJ, one_smul] using mkCuntzShiftOp_basis cuntzFlip cuntzFlip_injective
    (fun _ ↦ 1) (fun _ ↦ norm_one) y

theorem cuntzK_basis (y : CuntzIdx) :
    cuntzK (cuntzBasis y) = (if cuntzDepth y then (-1 : ℂ) else 1) • cuntzBasis y :=
  mkCuntzShiftOp_basis id Function.injective_id (fun y ↦ if cuntzDepth y then -1 else 1)
    (fun y ↦ by cases cuntzDepth y <;> simp) y

private theorem cuntzHilb_ext_inner {u v : CuntzHilb}
    (h : ∀ y : CuntzIdx, ⟪cuntzBasis y, u⟫_ℂ = ⟪cuntzBasis y, v⟫_ℂ) : u = v := by
  ext y
  simpa only [inner_cuntzBasis_left] using h y

theorem star_cuntzS1_basis (y : CuntzIdx) :
    (star cuntzS1) (cuntzBasis y) =
      if cuntzHead y = false then cuntzBasis (cuntzTail y) else 0 := by
  apply cuntzHilb_ext_inner
  intro z
  change ⟪cuntzBasis z, ContinuousLinearMap.adjoint cuntzS1 (cuntzBasis y)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, cuntzS1_basis, inner_cuntzBasis]
  by_cases hhead : cuntzHead y = false
  · rw [ite_eq_left hhead, inner_cuntzBasis]
    by_cases hz : z = cuntzTail y
    · subst hz
      have hy : cuntzPrepend false (cuntzTail y) = y := by
        rw [← hhead, cuntzPrepend_head_tail]
      rw [ite_eq_left hy, ite_eq_left rfl]
    · have hne : cuntzPrepend false z ≠ y := by
        intro heq
        have ht := congrArg cuntzTail heq
        rw [cuntzTail_prepend] at ht
        exact hz ht
      rw [ite_eq_right hne, ite_eq_right hz]
  · rw [ite_eq_right hhead, inner_zero_right]
    have hne : cuntzPrepend false z ≠ y := by
      intro heq
      have hh := congrArg cuntzHead heq
      rw [cuntzHead_prepend] at hh
      exact hhead hh.symm
    rw [ite_eq_right hne]

theorem star_cuntzS2_basis (y : CuntzIdx) :
    (star cuntzS2) (cuntzBasis y) =
      if cuntzHead y = true then cuntzBasis (cuntzTail y) else 0 := by
  apply cuntzHilb_ext_inner
  intro z
  change ⟪cuntzBasis z, ContinuousLinearMap.adjoint cuntzS2 (cuntzBasis y)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, cuntzS2_basis, inner_cuntzBasis]
  by_cases hhead : cuntzHead y = true
  · rw [ite_eq_left hhead, inner_cuntzBasis]
    by_cases hz : z = cuntzTail y
    · subst hz
      have hy : cuntzPrepend true (cuntzTail y) = y := by
        rw [← hhead, cuntzPrepend_head_tail]
      rw [ite_eq_left hy, ite_eq_left rfl]
    · have hne : cuntzPrepend true z ≠ y := by
        intro heq
        have ht := congrArg cuntzTail heq
        rw [cuntzTail_prepend] at ht
        exact hz ht
      rw [ite_eq_right hne, ite_eq_right hz]
  · rw [ite_eq_right hhead, inner_zero_right]
    have hne : cuntzPrepend true z ≠ y := by
      intro heq
      have hh := congrArg cuntzHead heq
      rw [cuntzHead_prepend] at hh
      exact hhead hh.symm
    rw [ite_eq_right hne]

theorem star_cuntzS1_mul_cuntzS1 : star cuntzS1 * cuntzS1 = 1 := by
  apply cuntzOp_ext_basis
  intro y
  change (star cuntzS1) (cuntzS1 (cuntzBasis y)) = cuntzBasis y
  rw [cuntzS1_basis, star_cuntzS1_basis, cuntzHead_prepend, ite_eq_left rfl, cuntzTail_prepend]

theorem star_cuntzS2_mul_cuntzS2 : star cuntzS2 * cuntzS2 = 1 := by
  apply cuntzOp_ext_basis
  intro y
  change (star cuntzS2) (cuntzS2 (cuntzBasis y)) = cuntzBasis y
  rw [cuntzS2_basis, star_cuntzS2_basis, cuntzHead_prepend, ite_eq_left rfl, cuntzTail_prepend]

theorem cuntzS1_mul_star_add_cuntzS2_mul_star :
    cuntzS1 * star cuntzS1 + cuntzS2 * star cuntzS2 = 1 := by
  apply cuntzOp_ext_basis
  intro y
  change cuntzS1 ((star cuntzS1) (cuntzBasis y)) + cuntzS2 ((star cuntzS2) (cuntzBasis y)) =
    cuntzBasis y
  rw [star_cuntzS1_basis, star_cuntzS2_basis]
  cases hh : cuntzHead y with
  | false =>
    simp only [↓reduceIte, Bool.false_eq_true, map_zero, add_zero, cuntzS1_basis]
    rw [← hh, cuntzPrepend_head_tail]
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, map_zero, zero_add, cuntzS2_basis]
    rw [← hh, cuntzPrepend_head_tail]

theorem star_cuntzJ : star cuntzJ = cuntzJ := by
  apply cuntzOp_ext_basis
  intro y
  apply cuntzHilb_ext_inner
  intro z
  change ⟪cuntzBasis z, ContinuousLinearMap.adjoint cuntzJ (cuntzBasis y)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, cuntzJ_basis, cuntzJ_basis, inner_cuntzBasis,
    inner_cuntzBasis]
  have hiff : cuntzFlip z = y ↔ z = cuntzFlip y := by
    constructor <;> intro h
    · rw [← h, cuntzFlip_involutive]
    · rw [h, cuntzFlip_involutive]
  by_cases h : z = cuntzFlip y
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

theorem cuntzJ_mul_cuntzJ : cuntzJ * cuntzJ = 1 := by
  apply cuntzOp_ext_basis
  intro y
  change cuntzJ (cuntzJ (cuntzBasis y)) = cuntzBasis y
  rw [cuntzJ_basis, cuntzJ_basis, cuntzFlip_involutive]

theorem star_cuntzK : star cuntzK = cuntzK := by
  apply cuntzOp_ext_basis
  intro y
  apply cuntzHilb_ext_inner
  intro z
  change ⟪cuntzBasis z, ContinuousLinearMap.adjoint cuntzK (cuntzBasis y)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, cuntzK_basis, cuntzK_basis, inner_smul_left,
    inner_smul_right, inner_cuntzBasis]
  by_cases h : z = y
  · subst h
    cases cuntzDepth z <;> simp
  · rw [ite_eq_right h, mul_zero, mul_zero]

theorem cuntzK_mul_cuntzK : cuntzK * cuntzK = 1 := by
  apply cuntzOp_ext_basis
  intro y
  change cuntzK (cuntzK (cuntzBasis y)) = cuntzBasis y
  rw [cuntzK_basis, map_smul, cuntzK_basis, smul_smul]
  cases cuntzDepth y <;> simp

theorem cuntzJ_conj_cuntzS1 : cuntzJ * cuntzS1 * cuntzJ = cuntzS2 := by
  apply cuntzOp_ext_basis
  intro y
  change cuntzJ (cuntzS1 (cuntzJ (cuntzBasis y))) = cuntzS2 (cuntzBasis y)
  rw [cuntzJ_basis, cuntzS1_basis, cuntzJ_basis, cuntzFlip_prepend, cuntzFlip_involutive,
    cuntzS2_basis]
  rfl

theorem cuntzJ_conj_cuntzS2 : cuntzJ * cuntzS2 * cuntzJ = cuntzS1 := by
  calc
    cuntzJ * cuntzS2 * cuntzJ = cuntzJ * (cuntzJ * cuntzS1 * cuntzJ) * cuntzJ := by
      rw [cuntzJ_conj_cuntzS1]
    _ = (cuntzJ * cuntzJ) * cuntzS1 * (cuntzJ * cuntzJ) := by simp only [mul_assoc]
    _ = cuntzS1 := by rw [cuntzJ_mul_cuntzJ, one_mul, mul_one]

theorem cuntzK_conj_cuntzS1 : cuntzK * cuntzS1 * cuntzK = -cuntzS1 := by
  apply cuntzOp_ext_basis
  intro y
  change cuntzK (cuntzS1 (cuntzK (cuntzBasis y))) = -(cuntzS1 (cuntzBasis y))
  rw [cuntzK_basis, map_smul, map_smul, cuntzS1_basis, cuntzK_basis, cuntzDepth_prepend, smul_smul]
  cases cuntzDepth y <;> simp

theorem cuntzK_conj_cuntzS2 : cuntzK * cuntzS2 * cuntzK = -cuntzS2 := by
  apply cuntzOp_ext_basis
  intro y
  change cuntzK (cuntzS2 (cuntzK (cuntzBasis y))) = -(cuntzS2 (cuntzBasis y))
  rw [cuntzK_basis, map_smul, map_smul, cuntzS2_basis, cuntzK_basis, cuntzDepth_prepend, smul_smul]
  cases cuntzDepth y <;> simp

theorem cuntzK_mul_cuntzJ : cuntzK * cuntzJ = -(cuntzJ * cuntzK) := by
  apply cuntzOp_ext_basis
  intro y
  change cuntzK (cuntzJ (cuntzBasis y)) = -(cuntzJ (cuntzK (cuntzBasis y)))
  rw [cuntzJ_basis, cuntzK_basis, cuntzK_basis, map_smul, cuntzJ_basis, cuntzDepth_flip]
  cases cuntzDepth y <;> simp

/-- Product of `cuntzS1` / `cuntzS2` along a finite binary word `w`. -/
private noncomputable def cuntzWordOp : List Bool → CuntzOp
  | [] => 1
  | false :: u => cuntzS1 * cuntzWordOp u
  | true :: u => cuntzS2 * cuntzWordOp u

private theorem cuntzWordOp_basis (w : List Bool) (y : CuntzIdx) :
    cuntzWordOp w (cuntzBasis y) = cuntzBasis (cuntzWord w y) := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | false =>
      change cuntzS1 (cuntzWordOp u (cuntzBasis y)) = _
      rw [ih, cuntzS1_basis]
      rfl
    | true =>
      change cuntzS2 (cuntzWordOp u (cuntzBasis y)) = _
      rw [ih, cuntzS2_basis]
      rfl

/-- Any bounded operator on `CuntzHilb` commuting with `cuntzS1` and `cuntzS2` is a scalar multiple
of `1`. -/
theorem cuntzOp_scalar_of_commute (Z : CuntzOp)
    (h1 : Commute Z cuntzS1) (h2 : Commute Z cuntzS2) :
    ∃ c : ℂ, Z = c • (1 : CuntzOp) := by
  let v : CuntzHilb := Z (cuntzBasis cuntzRoot)
  have hfix : (cuntzS1 * cuntzS2) v = v := by
    calc
      (cuntzS1 * cuntzS2) (Z (cuntzBasis cuntzRoot))
        = (cuntzS1 * cuntzS2 * Z) (cuntzBasis cuntzRoot) := rfl
      _ = (Z * (cuntzS1 * cuntzS2)) (cuntzBasis cuntzRoot) := by
          rw [mul_assoc, h2.symm.eq, ← mul_assoc, h1.symm.eq, mul_assoc]
      _ = Z (cuntzS1 (cuntzS2 (cuntzBasis cuntzRoot))) := rfl
      _ = Z (cuntzBasis cuntzRoot) := by
          rw [cuntzS2_basis, cuntzS1_basis, cuntzCycle_root]
  have hstep : ∀ y : CuntzIdx, v (cuntzPrepend false (cuntzPrepend true y)) = v y := by
    intro y
    calc
      v (cuntzPrepend false (cuntzPrepend true y))
        = ⟪cuntzBasis (cuntzPrepend false (cuntzPrepend true y)), v⟫_ℂ :=
            (inner_cuntzBasis_left _ _).symm
      _ = ⟪cuntzBasis (cuntzPrepend false (cuntzPrepend true y)), (cuntzS1 * cuntzS2) v⟫_ℂ := by
            rw [hfix]
      _ = ⟪cuntzBasis (cuntzPrepend false (cuntzPrepend true y)), cuntzS1 (cuntzS2 v)⟫_ℂ := rfl
      _ = v y := by
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
              star_cuntzS1_basis, cuntzHead_prepend, ite_eq_left rfl, cuntzTail_prepend,
              ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
              star_cuntzS2_basis, cuntzHead_prepend, ite_eq_left rfl, cuntzTail_prepend,
              inner_cuntzBasis_left]
  have hiter : ∀ (y : CuntzIdx) (k : ℕ),
      v ((fun z ↦ cuntzPrepend false (cuntzPrepend true z))^[k] y) = v y := by
    intro y k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hstep, ih]
  have hzero : ∀ y : CuntzIdx, y ≠ cuntzRoot → v y = 0 := by
    intro y hy
    let g : ℕ → CuntzIdx := fun k ↦ (fun z ↦ cuntzPrepend false (cuntzPrepend true z))^[k] y
    have hginj : Function.Injective g := by
      intro k₁ k₂ heq
      have hlen := congrArg (fun z : CuntzIdx ↦ z.1.1.length) heq
      dsimp only [g] at hlen
      rw [cuntzCycle_iter_length y hy k₁, cuntzCycle_iter_length y hy k₂] at hlen
      omega
    have hsum : Summable (fun z : CuntzIdx ↦ ‖v z‖ ^ 2) := by
      simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have htend : Filter.Tendsto (fun k : ℕ ↦ ‖v (g k)‖ ^ 2) Filter.atTop (nhds 0) :=
      hsum.tendsto_cofinite_zero.comp (hginj.tendsto_cofinite.mono_left Nat.cofinite_eq_atTop.ge)
    have hconst : (fun k : ℕ ↦ ‖v (g k)‖ ^ 2) = fun _ ↦ ‖v y‖ ^ 2 := by
      funext k
      rw [hiter y k]
    rw [hconst] at htend
    have h0 : ‖v y‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  let c : ℂ := v cuntzRoot
  have hv_eq : v = c • cuntzBasis cuntzRoot := by
    ext y
    by_cases hy : y = cuntzRoot
    · subst hy
      rw [lp.coeFn_smul, Pi.smul_apply, cuntzBasis_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
    · rw [hzero y hy, lp.coeFn_smul, Pi.smul_apply, cuntzBasis_apply, ite_eq_right hy, smul_zero]
  refine ⟨c, ?_⟩
  apply cuntzOp_ext_basis
  intro y
  rcases cuntzWord_root_surj y with ⟨w, rfl⟩
  have hcomm_w : Commute Z (cuntzWordOp w) := by
    induction w with
    | nil => exact Commute.one_right Z
    | cons a u ih =>
      cases a with
      | false => exact h1.mul_right ih
      | true => exact h2.mul_right ih
  calc
    Z (cuntzBasis (cuntzWord w cuntzRoot))
      = (Z * cuntzWordOp w) (cuntzBasis cuntzRoot) := by
          rw [← cuntzWordOp_basis]; rfl
    _ = (cuntzWordOp w * Z) (cuntzBasis cuntzRoot) := by rw [hcomm_w.eq]
    _ = cuntzWordOp w v := rfl
    _ = cuntzWordOp w (c • cuntzBasis cuntzRoot) := by rw [hv_eq]
    _ = c • cuntzBasis (cuntzWord w cuntzRoot) := by
          rw [map_smul, cuntzWordOp_basis]
    _ = (c • (1 : CuntzOp)) (cuntzBasis (cuntzWord w cuntzRoot)) := rfl

/-- The Cuntz C⋆-algebra `O₂ = C*(cuntzS1, cuntzS2)` inside `CuntzOp`. -/
noncomputable def cuntzSubalg : StarSubalgebra ℂ CuntzOp :=
  StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ ({cuntzS1, cuntzS2} : Set CuntzOp))

instance instIsClosedCuntzSubalg : IsClosed (cuntzSubalg : Set CuntzOp) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Carrier type of the `O₂` witness. -/
noncomputable abbrev CuntzAlg := ↥cuntzSubalg

noncomputable instance instPartialOrderCuntzAlg : PartialOrder CuntzAlg :=
  CStarAlgebra.spectralOrder CuntzAlg

noncomputable instance instStarOrderedRingCuntzAlg : StarOrderedRing CuntzAlg :=
  CStarAlgebra.spectralOrderedRing CuntzAlg

theorem cuntzS1_mem : cuntzS1 ∈ cuntzSubalg :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))

theorem cuntzS2_mem : cuntzS2 ∈ cuntzSubalg :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))

/-- First Cuntz isometry inside `CuntzAlg`. -/
noncomputable def cuntzS1Alg : CuntzAlg := ⟨cuntzS1, cuntzS1_mem⟩

/-- Second Cuntz isometry inside `CuntzAlg`. -/
noncomputable def cuntzS2Alg : CuntzAlg := ⟨cuntzS2, cuntzS2_mem⟩

instance instNontrivialCuntzAlg : Nontrivial CuntzAlg := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have hv := congrArg (fun T : CuntzAlg ↦ (T : CuntzOp) (cuntzBasis cuntzRoot) cuntzRoot) h
  change (cuntzBasis cuntzRoot) cuntzRoot = (0 : CuntzHilb) cuntzRoot at hv
  rw [cuntzBasis_apply, ite_eq_left rfl, lp.coeFn_zero, Pi.zero_apply] at hv
  exact one_ne_zero hv

theorem conj_mem_cuntzSubalg {U : CuntzOp} (hU_star : star U = U) (hU_sq : U * U = 1)
    (h1 : U * cuntzS1 * U ∈ cuntzSubalg) (h2 : U * cuntzS2 * U ∈ cuntzSubalg)
    {x : CuntzOp} (hx : x ∈ cuntzSubalg) :
    U * x * U ∈ cuntzSubalg := by
  let S : StarSubalgebra ℂ CuntzOp :=
    { carrier := { y : CuntzOp | U * y * U ∈ cuntzSubalg }
      mul_mem' := fun {a b} ha hb ↦ by
        change U * (a * b) * U ∈ cuntzSubalg
        have h : U * (a * b) * U = (U * a * U) * (U * b * U) := by
          calc
            U * (a * b) * U = U * a * (1 * b) * U := by rw [one_mul, ← mul_assoc]
            _ = U * a * ((U * U) * b) * U := by rw [hU_sq]
            _ = (U * a * U) * (U * b * U) := by simp only [mul_assoc]
        rw [h]
        exact cuntzSubalg.mul_mem ha hb
      one_mem' := by
        change U * 1 * U ∈ cuntzSubalg
        rw [mul_one, hU_sq]
        exact cuntzSubalg.one_mem
      add_mem' := fun {a b} ha hb ↦ by
        change U * (a + b) * U ∈ cuntzSubalg
        rw [mul_add, add_mul]
        exact cuntzSubalg.add_mem ha hb
      zero_mem' := by
        change U * 0 * U ∈ cuntzSubalg
        rw [mul_zero, zero_mul]
        exact cuntzSubalg.zero_mem
      algebraMap_mem' := fun c ↦ by
        change U * algebraMap ℂ CuntzOp c * U ∈ cuntzSubalg
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hU_sq,
          ← Algebra.algebraMap_eq_smul_one]
        exact cuntzSubalg.algebraMap_mem c
      star_mem' := fun {a} ha ↦ by
        change U * star a * U ∈ cuntzSubalg
        have h : U * star a * U = star (U * a * U) := by
          rw [star_mul, star_mul, hU_star, mul_assoc]
        rw [h]
        exact star_mem ha }
  have hclosed : IsClosed (S : Set CuntzOp) :=
    instIsClosedCuntzSubalg.preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hadj : StarAlgebra.adjoin ℂ ({cuntzS1, cuntzS2} : Set CuntzOp) ≤ S := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro y (rfl | rfl)
    · exact h1
    · exact h2
  exact StarSubalgebra.topologicalClosure_minimal hadj hclosed hx

/-- Unitary-involution `*-automorphism` on `CuntzAlg` induced by conjugation by `U`. -/
noncomputable def mkCuntzConjAut {U : CuntzOp} (hU_star : star U = U) (hU_sq : U * U = 1)
    (h1 : U * cuntzS1 * U ∈ cuntzSubalg) (h2 : U * cuntzS2 * U ∈ cuntzSubalg) :
    CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg where
  toFun x := ⟨U * (x : CuntzOp) * U, conj_mem_cuntzSubalg hU_star hU_sq h1 h2 x.2⟩
  invFun x := ⟨U * (x : CuntzOp) * U, conj_mem_cuntzSubalg hU_star hU_sq h1 h2 x.2⟩
  left_inv x := by
    apply Subtype.ext
    change U * (U * (x : CuntzOp) * U) * U = (x : CuntzOp)
    calc
      U * (U * (x : CuntzOp) * U) * U = (U * U) * (x : CuntzOp) * (U * U) := by
        simp only [mul_assoc]
      _ = (x : CuntzOp) := by rw [hU_sq, one_mul, mul_one]
  right_inv x := by
    apply Subtype.ext
    change U * (U * (x : CuntzOp) * U) * U = (x : CuntzOp)
    calc
      U * (U * (x : CuntzOp) * U) * U = (U * U) * (x : CuntzOp) * (U * U) := by
        simp only [mul_assoc]
      _ = (x : CuntzOp) := by rw [hU_sq, one_mul, mul_one]
  map_mul' a b := by
    apply Subtype.ext
    change U * ((a : CuntzOp) * (b : CuntzOp)) * U =
      (U * (a : CuntzOp) * U) * (U * (b : CuntzOp) * U)
    calc
      U * ((a : CuntzOp) * (b : CuntzOp)) * U = U * (a : CuntzOp) * (1 * (b : CuntzOp)) * U := by
        rw [one_mul, ← mul_assoc]
      _ = U * (a : CuntzOp) * ((U * U) * (b : CuntzOp)) * U := by rw [hU_sq]
      _ = (U * (a : CuntzOp) * U) * (U * (b : CuntzOp) * U) := by simp only [mul_assoc]
  map_add' a b := by
    apply Subtype.ext
    change U * ((a : CuntzOp) + (b : CuntzOp)) * U =
      U * (a : CuntzOp) * U + U * (b : CuntzOp) * U
    rw [mul_add, add_mul]
  map_smul' c a := by
    apply Subtype.ext
    change U * (c • (a : CuntzOp)) * U = c • (U * (a : CuntzOp) * U)
    rw [mul_smul_comm, smul_mul_assoc]
  map_star' a := by
    apply Subtype.ext
    change U * star (a : CuntzOp) * U = star (U * (a : CuntzOp) * U)
    rw [star_mul, star_mul, hU_star, mul_assoc]

/-- Causal-reversal `*-automorphism` on `CuntzAlg` swapping `cuntzS1Alg ↔ cuntzS2Alg`. -/
noncomputable def cuntzFlipAut : CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg :=
  mkCuntzConjAut star_cuntzJ cuntzJ_mul_cuntzJ
    (by rw [cuntzJ_conj_cuntzS1]; exact cuntzS2_mem)
    (by rw [cuntzJ_conj_cuntzS2]; exact cuntzS1_mem)

/-- Flux-parity `*-automorphism` on `CuntzAlg` negating `cuntzS1Alg` and `cuntzS2Alg`. -/
noncomputable def cuntzSignAut : CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg :=
  mkCuntzConjAut star_cuntzK cuntzK_mul_cuntzK
    (by rw [cuntzK_conj_cuntzS1]; exact cuntzSubalg.neg_mem cuntzS1_mem)
    (by rw [cuntzK_conj_cuntzS2]; exact cuntzSubalg.neg_mem cuntzS2_mem)

/-- Recursive directed subspace `cuntzDir` defined as the least closed `ℂ`-submodule of `CuntzAlg`
closed under `s₁ · s₁*`, `s₂ · s₂*`, and containing `s₁ · CuntzAlg · s₂*`. -/
noncomputable def cuntzDir : Submodule ℂ CuntzAlg :=
  sInf
    { S : Submodule ℂ CuntzAlg |
      IsClosed (S : Set CuntzAlg) ∧
      (∀ x ∈ S, cuntzS1Alg * x * star cuntzS1Alg ∈ S) ∧
      (∀ x ∈ S, cuntzS2Alg * x * star cuntzS2Alg ∈ S) ∧
      (∀ a : CuntzAlg, cuntzS1Alg * a * star cuntzS2Alg ∈ S) }

theorem cuntzDir_closed : IsClosed (cuntzDir : Set CuntzAlg) := by
  have heq : (cuntzDir : Set CuntzAlg) =
      ⋂ S ∈ { S : Submodule ℂ CuntzAlg |
        IsClosed (S : Set CuntzAlg) ∧
        (∀ x ∈ S, cuntzS1Alg * x * star cuntzS1Alg ∈ S) ∧
        (∀ x ∈ S, cuntzS2Alg * x * star cuntzS2Alg ∈ S) ∧
        (∀ a : CuntzAlg, cuntzS1Alg * a * star cuntzS2Alg ∈ S) }, (S : Set CuntzAlg) := by
    ext x
    simp [cuntzDir]
  rw [heq]
  exact isClosed_biInter fun _ hS ↦ hS.1

theorem cuntzDir_le (S : Submodule ℂ CuntzAlg) (hS : IsClosed (S : Set CuntzAlg))
    (h1 : ∀ x ∈ S, cuntzS1Alg * x * star cuntzS1Alg ∈ S)
    (h2 : ∀ x ∈ S, cuntzS2Alg * x * star cuntzS2Alg ∈ S)
    (h12 : ∀ a : CuntzAlg, cuntzS1Alg * a * star cuntzS2Alg ∈ S) :
    cuntzDir ≤ S :=
  sInf_le ⟨hS, h1, h2, h12⟩

theorem cuntzDir_left_mem {x : CuntzAlg} (hx : x ∈ cuntzDir) :
    cuntzS1Alg * x * star cuntzS1Alg ∈ cuntzDir := by
  rw [cuntzDir, Submodule.mem_sInf] at hx ⊢
  intro S hS
  exact hS.2.1 x (hx S hS)

theorem cuntzDir_right_mem {x : CuntzAlg} (hx : x ∈ cuntzDir) :
    cuntzS2Alg * x * star cuntzS2Alg ∈ cuntzDir := by
  rw [cuntzDir, Submodule.mem_sInf] at hx ⊢
  intro S hS
  exact hS.2.2.1 x (hx S hS)

theorem cuntzDir_cross_mem (a : CuntzAlg) :
    cuntzS1Alg * a * star cuntzS2Alg ∈ cuntzDir := by
  rw [cuntzDir, Submodule.mem_sInf]
  intro S hS
  exact hS.2.2.2 a

theorem cuntzS1Alg_star_mul : star cuntzS1Alg * cuntzS1Alg = 1 :=
  Subtype.ext star_cuntzS1_mul_cuntzS1

theorem cuntzS2Alg_star_mul : star cuntzS2Alg * cuntzS2Alg = 1 :=
  Subtype.ext star_cuntzS2_mul_cuntzS2

theorem cuntzAlg_range_add :
    cuntzS1Alg * star cuntzS1Alg + cuntzS2Alg * star cuntzS2Alg = 1 :=
  Subtype.ext cuntzS1_mul_star_add_cuntzS2_mul_star

theorem cuntzS1Alg_star_mul_S2 : star cuntzS1Alg * cuntzS2Alg = 0 := by
  apply Subtype.ext
  apply cuntzOp_ext_basis
  intro y
  change (star cuntzS1) (cuntzS2 (cuntzBasis y)) = 0
  rw [cuntzS2_basis, star_cuntzS1_basis, cuntzHead_prepend, ite_eq_right (by decide)]

theorem cuntzS2Alg_star_mul_S1 : star cuntzS2Alg * cuntzS1Alg = 0 := by
  have h := congrArg star cuntzS1Alg_star_mul_S2
  simpa [star_mul] using h

private theorem cuntzDir_mem_of_blocks {y : CuntzAlg}
    (h1 : star cuntzS1Alg * y * cuntzS1Alg ∈ cuntzDir)
    (h2 : star cuntzS2Alg * y * cuntzS2Alg ∈ cuntzDir)
    (h21 : star cuntzS2Alg * y * cuntzS1Alg = 0) :
    y ∈ cuntzDir := by
  have hdecomp : y =
      cuntzS1Alg * (star cuntzS1Alg * y * cuntzS1Alg) * star cuntzS1Alg +
      cuntzS2Alg * (star cuntzS2Alg * y * cuntzS2Alg) * star cuntzS2Alg +
      cuntzS1Alg * (star cuntzS1Alg * y * cuntzS2Alg) * star cuntzS2Alg := by
    have h11 : y = (cuntzS1Alg * star cuntzS1Alg + cuntzS2Alg * star cuntzS2Alg) * y *
        (cuntzS1Alg * star cuntzS1Alg + cuntzS2Alg * star cuntzS2Alg) := by
      rw [cuntzAlg_range_add, one_mul, mul_one]
    conv_lhs => rw [h11]
    simp only [add_mul, mul_add, mul_assoc]
    have hzero : cuntzS2Alg * (star cuntzS2Alg * (y * (cuntzS1Alg * star cuntzS1Alg))) = 0 := by
      calc
        cuntzS2Alg * (star cuntzS2Alg * (y * (cuntzS1Alg * star cuntzS1Alg)))
          = cuntzS2Alg * (star cuntzS2Alg * y * cuntzS1Alg) * star cuntzS1Alg := by
              simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    rw [hzero, add_zero]
    abel
  rw [hdecomp]
  exact cuntzDir.add_mem (cuntzDir.add_mem (cuntzDir_left_mem h1) (cuntzDir_right_mem h2))
    (cuntzDir_cross_mem _)

theorem cuntzDir_mem_iff (x : CuntzAlg) :
    x ∈ cuntzDir ↔
      star cuntzS1Alg * x * cuntzS1Alg ∈ cuntzDir ∧
      star cuntzS2Alg * x * cuntzS2Alg ∈ cuntzDir ∧
      star cuntzS2Alg * x * cuntzS1Alg = 0 := by
  constructor
  · intro hx
    let S : Submodule ℂ CuntzAlg :=
      { carrier := { y : CuntzAlg |
          star cuntzS1Alg * y * cuntzS1Alg ∈ cuntzDir ∧
          star cuntzS2Alg * y * cuntzS2Alg ∈ cuntzDir ∧
          star cuntzS2Alg * y * cuntzS1Alg = 0 }
        add_mem' := fun {a b} ha hb ↦ by
          refine ⟨?_, ?_, ?_⟩
          · rw [mul_add, add_mul]; exact cuntzDir.add_mem ha.1 hb.1
          · rw [mul_add, add_mul]; exact cuntzDir.add_mem ha.2.1 hb.2.1
          · rw [mul_add, add_mul, ha.2.2, hb.2.2, add_zero]
        zero_mem' := by simp [cuntzDir.zero_mem]
        smul_mem' := fun c {a} ha ↦ by
          refine ⟨?_, ?_, ?_⟩
          · rw [mul_smul_comm, smul_mul_assoc]; exact cuntzDir.smul_mem c ha.1
          · rw [mul_smul_comm, smul_mul_assoc]; exact cuntzDir.smul_mem c ha.2.1
          · rw [mul_smul_comm, smul_mul_assoc, ha.2.2, smul_zero] }
    have hS_closed : IsClosed (S : Set CuntzAlg) := by
      have h1 : IsClosed { y : CuntzAlg | star cuntzS1Alg * y * cuntzS1Alg ∈ cuntzDir } :=
        cuntzDir_closed.preimage ((continuous_const.mul continuous_id).mul continuous_const)
      have h2 : IsClosed { y : CuntzAlg | star cuntzS2Alg * y * cuntzS2Alg ∈ cuntzDir } :=
        cuntzDir_closed.preimage ((continuous_const.mul continuous_id).mul continuous_const)
      have h3 : IsClosed { y : CuntzAlg | star cuntzS2Alg * y * cuntzS1Alg = 0 } :=
        isClosed_eq ((continuous_const.mul continuous_id).mul continuous_const) continuous_const
      exact h1.inter (h2.inter h3)
    have hle : cuntzDir ≤ S := by
      refine cuntzDir_le S hS_closed ?_ ?_ ?_
      · intro y hy
        have hy_dir : y ∈ cuntzDir := cuntzDir_mem_of_blocks hy.1 hy.2.1 hy.2.2
        refine ⟨?_, ?_, ?_⟩
        · have h : star cuntzS1Alg * (cuntzS1Alg * y * star cuntzS1Alg) * cuntzS1Alg = y := by
            calc
              star cuntzS1Alg * (cuntzS1Alg * y * star cuntzS1Alg) * cuntzS1Alg
                = (star cuntzS1Alg * cuntzS1Alg) * y * (star cuntzS1Alg * cuntzS1Alg) := by
                    simp only [mul_assoc]
              _ = y := by rw [cuntzS1Alg_star_mul, one_mul, mul_one]
          rwa [h]
        · have h : star cuntzS2Alg * (cuntzS1Alg * y * star cuntzS1Alg) * cuntzS2Alg = 0 := by
            calc
              star cuntzS2Alg * (cuntzS1Alg * y * star cuntzS1Alg) * cuntzS2Alg
                = (star cuntzS2Alg * cuntzS1Alg) * y * (star cuntzS1Alg * cuntzS2Alg) := by
                    simp only [mul_assoc]
              _ = 0 := by rw [cuntzS2Alg_star_mul_S1, zero_mul, zero_mul]
          rw [h]; exact cuntzDir.zero_mem
        · calc
            star cuntzS2Alg * (cuntzS1Alg * y * star cuntzS1Alg) * cuntzS1Alg
              = (star cuntzS2Alg * cuntzS1Alg) * y * (star cuntzS1Alg * cuntzS1Alg) := by
                  simp only [mul_assoc]
            _ = 0 := by rw [cuntzS2Alg_star_mul_S1, zero_mul, zero_mul]
      · intro y hy
        have hy_dir : y ∈ cuntzDir := cuntzDir_mem_of_blocks hy.1 hy.2.1 hy.2.2
        refine ⟨?_, ?_, ?_⟩
        · have h : star cuntzS1Alg * (cuntzS2Alg * y * star cuntzS2Alg) * cuntzS1Alg = 0 := by
            calc
              star cuntzS1Alg * (cuntzS2Alg * y * star cuntzS2Alg) * cuntzS1Alg
                = (star cuntzS1Alg * cuntzS2Alg) * y * (star cuntzS2Alg * cuntzS1Alg) := by
                    simp only [mul_assoc]
              _ = 0 := by rw [cuntzS1Alg_star_mul_S2, zero_mul, zero_mul]
          rw [h]; exact cuntzDir.zero_mem
        · have h : star cuntzS2Alg * (cuntzS2Alg * y * star cuntzS2Alg) * cuntzS2Alg = y := by
            calc
              star cuntzS2Alg * (cuntzS2Alg * y * star cuntzS2Alg) * cuntzS2Alg
                = (star cuntzS2Alg * cuntzS2Alg) * y * (star cuntzS2Alg * cuntzS2Alg) := by
                    simp only [mul_assoc]
              _ = y := by rw [cuntzS2Alg_star_mul, one_mul, mul_one]
          rwa [h]
        · calc
            star cuntzS2Alg * (cuntzS2Alg * y * star cuntzS2Alg) * cuntzS1Alg
              = (star cuntzS2Alg * cuntzS2Alg) * y * (star cuntzS2Alg * cuntzS1Alg) := by
                  simp only [mul_assoc]
            _ = 0 := by rw [cuntzS2Alg_star_mul_S1, mul_zero]
      · intro a
        refine ⟨?_, ?_, ?_⟩
        · have h : star cuntzS1Alg * (cuntzS1Alg * a * star cuntzS2Alg) * cuntzS1Alg = 0 := by
            calc
              star cuntzS1Alg * (cuntzS1Alg * a * star cuntzS2Alg) * cuntzS1Alg
                = (star cuntzS1Alg * cuntzS1Alg) * a * (star cuntzS2Alg * cuntzS1Alg) := by
                    simp only [mul_assoc]
              _ = 0 := by rw [cuntzS2Alg_star_mul_S1, mul_zero]
          rw [h]; exact cuntzDir.zero_mem
        · have h : star cuntzS2Alg * (cuntzS1Alg * a * star cuntzS2Alg) * cuntzS2Alg = 0 := by
            calc
              star cuntzS2Alg * (cuntzS1Alg * a * star cuntzS2Alg) * cuntzS2Alg
                = (star cuntzS2Alg * cuntzS1Alg) * a * (star cuntzS2Alg * cuntzS2Alg) := by
                    simp only [mul_assoc]
              _ = 0 := by rw [cuntzS2Alg_star_mul_S1, zero_mul, zero_mul]
          rw [h]; exact cuntzDir.zero_mem
        · calc
            star cuntzS2Alg * (cuntzS1Alg * a * star cuntzS2Alg) * cuntzS1Alg
              = (star cuntzS2Alg * cuntzS1Alg) * a * (star cuntzS2Alg * cuntzS1Alg) := by
                  simp only [mul_assoc]
            _ = 0 := by rw [cuntzS2Alg_star_mul_S1, zero_mul, zero_mul]
    exact hle hx
  · rintro ⟨h1, h2, h21⟩
    exact cuntzDir_mem_of_blocks h1 h2 h21

/-- Every element of `cuntzDir` has vanishing diagonal matrix elements on `cuntzBasis`. -/
theorem cuntzDir_inner_diag_eq_zero {x : CuntzAlg} (hx : x ∈ cuntzDir) (y : CuntzIdx) :
    ⟪cuntzBasis y, (x : CuntzOp) (cuntzBasis y)⟫_ℂ = 0 := by
  let S : Submodule ℂ CuntzAlg :=
    { carrier :=
        { u : CuntzAlg | ∀ z : CuntzIdx, ⟪cuntzBasis z, (u : CuntzOp) (cuntzBasis z)⟫_ℂ = 0 }
      add_mem' := fun {a b} ha hb z ↦ by
        change ⟪cuntzBasis z, (a : CuntzOp) (cuntzBasis z) + (b : CuntzOp) (cuntzBasis z)⟫_ℂ = 0
        rw [inner_add_right, ha z, hb z, add_zero]
      zero_mem' := fun z ↦ by
        change ⟪cuntzBasis z, (0 : CuntzHilb)⟫_ℂ = 0
        exact inner_zero_right _
      smul_mem' := fun c {a} ha z ↦ by
        change ⟪cuntzBasis z, c • (a : CuntzOp) (cuntzBasis z)⟫_ℂ = 0
        rw [inner_smul_right, ha z, mul_zero] }
  have hS_closed : IsClosed (S : Set CuntzAlg) := by
    have heq : (S : Set CuntzAlg) =
        ⋂ z : CuntzIdx,
          { u : CuntzAlg | ⟪cuntzBasis z, (u : CuntzOp) (cuntzBasis z)⟫_ℂ = 0 } := by
      ext u; simp [S]
    rw [heq]
    refine isClosed_iInter fun z ↦ ?_
    refine isClosed_eq ?_ continuous_const
    exact continuous_const.inner
      ((ContinuousLinearMap.apply ℂ CuntzHilb (cuntzBasis z)).continuous.comp
        continuous_subtype_val)
  have hle : cuntzDir ≤ S := by
    refine cuntzDir_le S hS_closed ?_ ?_ ?_
    · intro u hu z
      change ⟪cuntzBasis z, cuntzS1 ((u : CuntzOp) ((star cuntzS1) (cuntzBasis z)))⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        star_cuntzS1_basis]
      by_cases hh : cuntzHead z = false
      · rw [ite_eq_left hh]
        exact hu (cuntzTail z)
      · rw [ite_eq_right hh, map_zero, inner_zero_left]
    · intro u hu z
      change ⟪cuntzBasis z, cuntzS2 ((u : CuntzOp) ((star cuntzS2) (cuntzBasis z)))⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        star_cuntzS2_basis]
      by_cases hh : cuntzHead z = true
      · rw [ite_eq_left hh]
        exact hu (cuntzTail z)
      · rw [ite_eq_right hh, map_zero, inner_zero_left]
    · intro a z
      change ⟪cuntzBasis z, cuntzS1 ((a : CuntzOp) ((star cuntzS2) (cuntzBasis z)))⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        star_cuntzS1_basis, star_cuntzS2_basis]
      cases cuntzHead z with
      | false => simp
      | true => simp
  exact hle hx y

/-- Positive elements of `CuntzAlg` with zero diagonal on `cuntzBasis` vanish. -/
theorem cuntzAlg_eq_zero_of_nonneg_of_diag_zero {x : CuntzAlg} (hpos : (0 : CuntzAlg) ≤ x)
    (hdiag : ∀ y : CuntzIdx, ⟪cuntzBasis y, (x : CuntzOp) (cuntzBasis y)⟫_ℂ = 0) :
    x = 0 := by
  have hmem : x ∈ AddSubmonoid.closure (Set.range fun a : CuntzAlg ↦ star a * a) :=
    StarOrderedRing.nonneg_iff.mp hpos
  have hnn : ∀ u ∈ AddSubmonoid.closure (Set.range fun a : CuntzAlg ↦ star a * a),
      ∀ y : CuntzIdx, 0 ≤ (⟪cuntzBasis y, (u : CuntzOp) (cuntzBasis y)⟫_ℂ).re := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem w hw =>
      rcases hw with ⟨a, rfl⟩
      intro y
      change 0 ≤ (⟪cuntzBasis y, (star (a : CuntzOp)) ((a : CuntzOp) (cuntzBasis y))⟫_ℂ).re
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      change 0 ≤ ((‖(a : CuntzOp) (cuntzBasis y)‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
    | zero =>
      intro y
      change 0 ≤ (⟪cuntzBasis y, (0 : CuntzHilb)⟫_ℂ).re
      rw [inner_zero_right, Complex.zero_re]
    | add u v _ _ ihu ihv =>
      intro y
      change 0 ≤ (⟪cuntzBasis y, (u : CuntzOp) (cuntzBasis y) + (v : CuntzOp) (cuntzBasis y)⟫_ℂ).re
      rw [inner_add_right, Complex.add_re]
      exact add_nonneg (ihu y) (ihv y)
  have hzero_all : ∀ u ∈ AddSubmonoid.closure (Set.range fun a : CuntzAlg ↦ star a * a),
      (∀ y : CuntzIdx, (⟪cuntzBasis y, (u : CuntzOp) (cuntzBasis y)⟫_ℂ).re = 0) → u = 0 := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem w hw =>
      rcases hw with ⟨a, rfl⟩
      intro hre
      have ha0 : a = 0 := by
        apply Subtype.ext
        apply cuntzOp_ext_basis
        intro y
        have hy := hre y
        change (⟪cuntzBasis y, (star (a : CuntzOp)) ((a : CuntzOp) (cuntzBasis y))⟫_ℂ).re = 0 at hy
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K] at hy
        change ((‖(a : CuntzOp) (cuntzBasis y)‖ : ℂ) ^ 2).re = 0 at hy
        rw [← Complex.ofReal_pow, Complex.ofReal_re] at hy
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
      dsimp only
      rw [ha0, mul_zero]
    | zero => intro _; rfl
    | add u v hu hv ihu ihv =>
      intro hre
      have hu0 : u = 0 := ihu fun y ↦ by
        have hy := hre y
        change (⟪cuntzBasis y, (u : CuntzOp) (cuntzBasis y) + (v : CuntzOp) (cuntzBasis y)⟫_ℂ).re =
          0 at hy
        rw [inner_add_right, Complex.add_re] at hy
        linarith [hnn u hu y, hnn v hv y]
      have hv0 : v = 0 := ihv fun y ↦ by
        have hy := hre y
        change (⟪cuntzBasis y, (u : CuntzOp) (cuntzBasis y) + (v : CuntzOp) (cuntzBasis y)⟫_ℂ).re =
          0 at hy
        rw [inner_add_right, Complex.add_re] at hy
        linarith [hnn u hu y, hnn v hv y]
      rw [hu0, hv0, add_zero]
  exact hzero_all x hmem fun y ↦ by rw [hdiag y, Complex.zero_re]

theorem cuntzAlg_topClosure_adjoin :
    StarSubalgebra.topologicalClosure
      (StarAlgebra.adjoin ℂ ({cuntzS1Alg, cuntzS2Alg} : Set CuntzAlg)) = ⊤ := by
  apply top_unique
  intro x _
  let T : StarSubalgebra ℂ CuntzAlg :=
    StarSubalgebra.topologicalClosure
      (StarAlgebra.adjoin ℂ ({cuntzS1Alg, cuntzS2Alg} : Set CuntzAlg))
  have hS1 : cuntzS1Alg ∈ T :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hS2 : cuntzS2Alg ∈ T :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))
  let U : StarSubalgebra ℂ CuntzOp :=
    { carrier := { y : CuntzOp | ∃ hy : y ∈ cuntzSubalg, (⟨y, hy⟩ : CuntzAlg) ∈ T }
      mul_mem' := fun {a b} ⟨ha, haT⟩ ⟨hb, hbT⟩ ↦
        ⟨cuntzSubalg.mul_mem ha hb, T.mul_mem haT hbT⟩
      one_mem' := ⟨cuntzSubalg.one_mem, T.one_mem⟩
      add_mem' := fun {a b} ⟨ha, haT⟩ ⟨hb, hbT⟩ ↦
        ⟨cuntzSubalg.add_mem ha hb, T.add_mem haT hbT⟩
      zero_mem' := ⟨cuntzSubalg.zero_mem, T.zero_mem⟩
      algebraMap_mem' := fun c ↦ ⟨cuntzSubalg.algebraMap_mem c, T.algebraMap_mem c⟩
      star_mem' := fun {a} ⟨ha, haT⟩ ↦ ⟨star_mem ha, star_mem haT⟩ }
  have hU_closed : IsClosed (U : Set CuntzOp) := by
    have hT_closed : IsClosed (T : Set CuntzAlg) :=
      StarSubalgebra.isClosed_topologicalClosure _
    have heq : (U : Set CuntzOp) = Subtype.val '' (T : Set CuntzAlg) := by
      ext y
      constructor
      · rintro ⟨hy, hyT⟩
        exact ⟨⟨y, hy⟩, hyT, rfl⟩
      · rintro ⟨⟨z, hz⟩, hzT, rfl⟩
        exact ⟨hz, hzT⟩
    rw [heq]
    exact instIsClosedCuntzSubalg.isClosedEmbedding_subtypeVal.isClosedMap _ hT_closed
  have hadj : StarAlgebra.adjoin ℂ ({cuntzS1, cuntzS2} : Set CuntzOp) ≤ U := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro y (rfl | rfl)
    · exact ⟨cuntzS1_mem, hS1⟩
    · exact ⟨cuntzS2_mem, hS2⟩
  have hle : cuntzSubalg ≤ U := StarSubalgebra.topologicalClosure_minimal hadj hU_closed
  rcases hle x.2 with ⟨_, hxT⟩
  exact hxT

/-- C⋆-algebraic witness `cuntzModel : BoundedSystem.{0}` realizing `O₂` on `CuntzHilb`. -/
noncomputable def cuntzModel : BoundedSystem.{0} where
  Alg := CuntzAlg
  cstar := inferInstance
  partialOrder := instPartialOrderCuntzAlg
  starOrdered := instStarOrderedRingCuntzAlg
  nontrivial := instNontrivialCuntzAlg
  cuntz_gen :=
    ⟨cuntzS1Alg, cuntzS2Alg, cuntzS1Alg_star_mul, cuntzS2Alg_star_mul, cuntzAlg_range_add,
      cuntzAlg_topClosure_adjoin⟩

private theorem cuntzDir_mul_mem {x y : CuntzAlg} (hx : x ∈ cuntzDir) (hy : y ∈ cuntzDir) :
    x * y ∈ cuntzDir := by
  let S : Submodule ℂ CuntzAlg :=
    { carrier := { u : CuntzAlg | ∀ v ∈ cuntzDir, u * v ∈ cuntzDir }
      add_mem' := fun {a b} ha hb v hv ↦ by
        rw [add_mul]; exact cuntzDir.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ ↦ by rw [zero_mul]; exact cuntzDir.zero_mem
      smul_mem' := fun c {a} ha v hv ↦ by
        rw [smul_mul_assoc]; exact cuntzDir.smul_mem c (ha v hv) }
  have hS_closed : IsClosed (S : Set CuntzAlg) := by
    have heq : (S : Set CuntzAlg) =
        ⋂ v : cuntzDir, { u : CuntzAlg | u * (v : CuntzAlg) ∈ cuntzDir } := by
      ext u; simp [S]
    rw [heq]
    exact isClosed_iInter fun _ ↦ cuntzDir_closed.preimage (continuous_id.mul continuous_const)
  have hle : cuntzDir ≤ S := by
    refine cuntzDir_le S hS_closed ?_ ?_ ?_
    · intro u hu v hv
      have hv1 : star cuntzS1Alg * v * cuntzS1Alg ∈ cuntzDir := ((cuntzDir_mem_iff v).mp hv).1
      rw [cuntzDir_mem_iff]
      refine ⟨?_, ?_, ?_⟩
      · have h : star cuntzS1Alg * (cuntzS1Alg * u * star cuntzS1Alg * v) * cuntzS1Alg =
            u * (star cuntzS1Alg * v * cuntzS1Alg) := by
          calc star cuntzS1Alg * (cuntzS1Alg * u * star cuntzS1Alg * v) * cuntzS1Alg
              = (star cuntzS1Alg * cuntzS1Alg) * (u * (star cuntzS1Alg * v * cuntzS1Alg)) := by
                simp only [mul_assoc]
            _ = u * (star cuntzS1Alg * v * cuntzS1Alg) := by rw [cuntzS1Alg_star_mul, one_mul]
        rw [h]; exact hu _ hv1
      · have h : star cuntzS2Alg * (cuntzS1Alg * u * star cuntzS1Alg * v) * cuntzS2Alg = 0 := by
          calc star cuntzS2Alg * (cuntzS1Alg * u * star cuntzS1Alg * v) * cuntzS2Alg
              = (star cuntzS2Alg * cuntzS1Alg) * (u * star cuntzS1Alg * v * cuntzS2Alg) := by
                simp only [mul_assoc]
            _ = 0 := by rw [cuntzS2Alg_star_mul_S1, zero_mul]
        rw [h]; exact cuntzDir.zero_mem
      · calc star cuntzS2Alg * (cuntzS1Alg * u * star cuntzS1Alg * v) * cuntzS1Alg
            = (star cuntzS2Alg * cuntzS1Alg) * (u * star cuntzS1Alg * v * cuntzS1Alg) := by
              simp only [mul_assoc]
          _ = 0 := by rw [cuntzS2Alg_star_mul_S1, zero_mul]
    · intro u hu v hv
      have hv2 : star cuntzS2Alg * v * cuntzS2Alg ∈ cuntzDir := ((cuntzDir_mem_iff v).mp hv).2.1
      have hv21 : star cuntzS2Alg * v * cuntzS1Alg = 0 := ((cuntzDir_mem_iff v).mp hv).2.2
      rw [cuntzDir_mem_iff]
      refine ⟨?_, ?_, ?_⟩
      · have h : star cuntzS1Alg * (cuntzS2Alg * u * star cuntzS2Alg * v) * cuntzS1Alg = 0 := by
          calc star cuntzS1Alg * (cuntzS2Alg * u * star cuntzS2Alg * v) * cuntzS1Alg
              = (star cuntzS1Alg * cuntzS2Alg) * (u * star cuntzS2Alg * v * cuntzS1Alg) := by
                simp only [mul_assoc]
            _ = 0 := by rw [cuntzS1Alg_star_mul_S2, zero_mul]
        rw [h]; exact cuntzDir.zero_mem
      · have h : star cuntzS2Alg * (cuntzS2Alg * u * star cuntzS2Alg * v) * cuntzS2Alg =
            u * (star cuntzS2Alg * v * cuntzS2Alg) := by
          calc star cuntzS2Alg * (cuntzS2Alg * u * star cuntzS2Alg * v) * cuntzS2Alg
              = (star cuntzS2Alg * cuntzS2Alg) * (u * (star cuntzS2Alg * v * cuntzS2Alg)) := by
                simp only [mul_assoc]
            _ = u * (star cuntzS2Alg * v * cuntzS2Alg) := by rw [cuntzS2Alg_star_mul, one_mul]
        rw [h]; exact hu _ hv2
      · calc star cuntzS2Alg * (cuntzS2Alg * u * star cuntzS2Alg * v) * cuntzS1Alg
            = (star cuntzS2Alg * cuntzS2Alg) * u * (star cuntzS2Alg * v * cuntzS1Alg) := by
              simp only [mul_assoc]
          _ = 0 := by rw [hv21, mul_zero]
    · intro a v hv
      have hv21 : star cuntzS2Alg * v * cuntzS1Alg = 0 := ((cuntzDir_mem_iff v).mp hv).2.2
      rw [cuntzDir_mem_iff]
      refine ⟨?_, ?_, ?_⟩
      · have h : star cuntzS1Alg * (cuntzS1Alg * a * star cuntzS2Alg * v) * cuntzS1Alg = 0 := by
          calc star cuntzS1Alg * (cuntzS1Alg * a * star cuntzS2Alg * v) * cuntzS1Alg
              = (star cuntzS1Alg * cuntzS1Alg) * a * (star cuntzS2Alg * v * cuntzS1Alg) := by
                simp only [mul_assoc]
            _ = 0 := by rw [hv21, mul_zero]
        rw [h]; exact cuntzDir.zero_mem
      · have h : star cuntzS2Alg * (cuntzS1Alg * a * star cuntzS2Alg * v) * cuntzS2Alg = 0 := by
          calc star cuntzS2Alg * (cuntzS1Alg * a * star cuntzS2Alg * v) * cuntzS2Alg
              = (star cuntzS2Alg * cuntzS1Alg) * (a * star cuntzS2Alg * v * cuntzS2Alg) := by
                simp only [mul_assoc]
            _ = 0 := by rw [cuntzS2Alg_star_mul_S1, zero_mul]
        rw [h]; exact cuntzDir.zero_mem
      · calc star cuntzS2Alg * (cuntzS1Alg * a * star cuntzS2Alg * v) * cuntzS1Alg
            = (star cuntzS2Alg * cuntzS1Alg) * (a * star cuntzS2Alg * v * cuntzS1Alg) := by
              simp only [mul_assoc]
          _ = 0 := by rw [cuntzS2Alg_star_mul_S1, zero_mul]
  exact hle hx y hy

private theorem cuntzDir_generated :
    StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ (cuntzDir : Set CuntzAlg)) = ⊤ := by
  let A : StarSubalgebra ℂ CuntzAlg :=
    StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ (cuntzDir : Set CuntzAlg))
  have hdir_le : ∀ x ∈ cuntzDir, x ∈ A := fun x hx ↦
    StarSubalgebra.le_topologicalClosure _
      (StarAlgebra.subset_adjoin ℂ (cuntzDir : Set CuntzAlg) hx)
  have he : cuntzS1Alg * star cuntzS2Alg ∈ A := hdir_le _ (by simpa using cuntzDir_cross_mem 1)
  have hes : cuntzS2Alg * star cuntzS1Alg ∈ A := by
    have h := star_mem he; simpa [star_mul, star_star] using h
  have hp2 : cuntzS2Alg * star cuntzS2Alg ∈ A := by
    have h : (cuntzS2Alg * star cuntzS1Alg) * (cuntzS1Alg * star cuntzS2Alg) =
        cuntzS2Alg * star cuntzS2Alg := by
      calc (cuntzS2Alg * star cuntzS1Alg) * (cuntzS1Alg * star cuntzS2Alg)
          = cuntzS2Alg * (star cuntzS1Alg * cuntzS1Alg) * star cuntzS2Alg := by
            simp only [mul_assoc]
        _ = cuntzS2Alg * star cuntzS2Alg := by rw [cuntzS1Alg_star_mul, mul_one]
    rw [← h]; exact mul_mem hes he
  have hx1 : cuntzS1Alg * cuntzS1Alg * star cuntzS2Alg ∈ A :=
    hdir_le _ (cuntzDir_cross_mem cuntzS1Alg)
  have hx2 : cuntzS1Alg * cuntzS2Alg * star cuntzS2Alg ∈ A :=
    hdir_le _ (cuntzDir_cross_mem cuntzS2Alg)
  have hs1 : cuntzS1Alg ∈ A := by
    have heq : (cuntzS1Alg * cuntzS1Alg * star cuntzS2Alg) * (cuntzS2Alg * star cuntzS1Alg) +
        (cuntzS1Alg * cuntzS2Alg * star cuntzS2Alg) * (cuntzS2Alg * star cuntzS2Alg) =
        cuntzS1Alg := by
      calc (cuntzS1Alg * cuntzS1Alg * star cuntzS2Alg) * (cuntzS2Alg * star cuntzS1Alg) +
            (cuntzS1Alg * cuntzS2Alg * star cuntzS2Alg) * (cuntzS2Alg * star cuntzS2Alg)
          = cuntzS1Alg * cuntzS1Alg * (star cuntzS2Alg * cuntzS2Alg) * star cuntzS1Alg +
              cuntzS1Alg * cuntzS2Alg * (star cuntzS2Alg * cuntzS2Alg) * star cuntzS2Alg := by
            simp only [mul_assoc]
        _ = cuntzS1Alg * (cuntzS1Alg * star cuntzS1Alg + cuntzS2Alg * star cuntzS2Alg) := by
            rw [cuntzS2Alg_star_mul, mul_one, mul_add]; simp only [mul_assoc, one_mul]
        _ = cuntzS1Alg := by rw [cuntzAlg_range_add, mul_one]
    rw [← heq]; exact add_mem (mul_mem hx1 hes) (mul_mem hx2 hp2)
  have hs2 : cuntzS2Alg ∈ A := by
    have heq : (cuntzS2Alg * star cuntzS1Alg) * (cuntzS1Alg * cuntzS1Alg * star cuntzS2Alg) *
        (cuntzS2Alg * star cuntzS1Alg) +
        (cuntzS2Alg * star cuntzS1Alg) * (cuntzS1Alg * cuntzS2Alg * star cuntzS2Alg) =
        cuntzS2Alg := by
      calc (cuntzS2Alg * star cuntzS1Alg) * (cuntzS1Alg * cuntzS1Alg * star cuntzS2Alg) *
            (cuntzS2Alg * star cuntzS1Alg) +
            (cuntzS2Alg * star cuntzS1Alg) * (cuntzS1Alg * cuntzS2Alg * star cuntzS2Alg)
          = cuntzS2Alg * (star cuntzS1Alg * cuntzS1Alg) * cuntzS1Alg *
              (star cuntzS2Alg * cuntzS2Alg) * star cuntzS1Alg +
              cuntzS2Alg * (star cuntzS1Alg * cuntzS1Alg) * cuntzS2Alg * star cuntzS2Alg := by
            simp only [mul_assoc]
        _ = cuntzS2Alg * (cuntzS1Alg * star cuntzS1Alg + cuntzS2Alg * star cuntzS2Alg) := by
            rw [cuntzS1Alg_star_mul, cuntzS2Alg_star_mul, mul_one, mul_add]
            simp only [mul_assoc, mul_one]
        _ = cuntzS2Alg := by rw [cuntzAlg_range_add, mul_one]
    rw [← heq]; exact add_mem (mul_mem (mul_mem hes hx1) hes) (mul_mem hes hx2)
  have hadj : StarAlgebra.adjoin ℂ ({cuntzS1Alg, cuntzS2Alg} : Set CuntzAlg) ≤ A := by
    rw [StarAlgebra.adjoin_le_iff]; rintro x (rfl | rfl)
    · exact hs1
    · exact hs2
  have htop := StarSubalgebra.topologicalClosure_minimal hadj
    (StarSubalgebra.isClosed_topologicalClosure _)
  rw [cuntzAlg_topClosure_adjoin] at htop
  exact top_unique htop

/-- Every `BoundedSystem` is `*-algebra`-isomorphic to `cuntzModel`, identifying a directed subspace
`D` with `cuntzDir`. -/
theorem iso_cuntzModel (B : BoundedSystem.{u}) :
    ∃ (D : Submodule ℂ B.Alg) (Φ : B.Alg ≃⋆ₐ[ℂ] CuntzAlg),
      B.IsDirectedSubspace D ∧ ∀ x : B.Alg, Φ x ∈ cuntzDir ↔ x ∈ D := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, hgenB⟩
  have hgenB' : ∀ S : StarSubalgebra ℂ B.Alg, IsClosed (S : Set B.Alg) →
      s₁ ∈ S → s₂ ∈ S → ∀ x : B.Alg, x ∈ S := by
    intro S hS hs1 hs2 x
    have hadj : StarAlgebra.adjoin ℂ ({s₁, s₂} : Set B.Alg) ≤ S := by
      rw [StarAlgebra.adjoin_le_iff]; rintro y (rfl | rfl) <;> assumption
    have hcl := StarSubalgebra.topologicalClosure_minimal hadj hS
    rw [hgenB] at hcl
    exact hcl trivial
  have hgenC' : ∀ S : StarSubalgebra ℂ CuntzAlg, IsClosed (S : Set CuntzAlg) →
      cuntzS1Alg ∈ S → cuntzS2Alg ∈ S → ∀ y : CuntzAlg, y ∈ S := by
    intro S hS ht1' ht2' y
    have hadj : StarAlgebra.adjoin ℂ ({cuntzS1Alg, cuntzS2Alg} : Set CuntzAlg) ≤ S := by
      rw [StarAlgebra.adjoin_le_iff]; rintro z (rfl | rfl) <;> assumption
    have hcl := StarSubalgebra.topologicalClosure_minimal hadj hS
    rw [cuntzAlg_topClosure_adjoin] at hcl
    exact hcl trivial
  obtain ⟨Φ, _, _, _⟩ := existsUnique_cuntz_starAlgEquiv h1 h2 hsum hgenB'
    cuntzS1Alg_star_mul cuntzS2Alg_star_mul cuntzAlg_range_add hgenC'
  let D : Submodule ℂ B.Alg := cuntzDir.comap Φ.toAlgEquiv.toLinearMap
  have hD_closed : IsClosed (D : Set B.Alg) :=
    cuntzDir_closed.preimage (StarAlgEquiv.isometry Φ).continuous
  have hD_mul : ∀ x ∈ D, ∀ y ∈ D, x * y ∈ D := fun x hx y hy ↦ by
    change Φ (x * y) ∈ cuntzDir; rw [map_mul]; exact cuntzDir_mul_mem hx hy
  have hD_acyc : ∀ x ∈ D, (0 : B.Alg) ≤ x → x = 0 := fun x hx hpos ↦ by
    have hpos' : (0 : CuntzAlg) ≤ Φ x := by
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hpos
      rcases hpos with ⟨y, rfl⟩
      rw [map_mul, map_star]
      exact star_mul_self_nonneg (Φ y)
    have h0 : Φ x = 0 :=
      cuntzAlg_eq_zero_of_nonneg_of_diag_zero hpos' (cuntzDir_inner_diag_eq_zero hx)
    exact Φ.injective (h0.trans (map_zero Φ).symm)
  have hD_gen : StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ (D : Set B.Alg)) = ⊤ := by
    let A : StarSubalgebra ℂ B.Alg :=
      StarSubalgebra.topologicalClosure (StarAlgebra.adjoin ℂ (D : Set B.Alg))
    let AC : StarSubalgebra ℂ CuntzAlg := A.map Φ.toStarAlgHom
    have hAC_closed : IsClosed (AC : Set CuntzAlg) := by
      have heq : (AC : Set CuntzAlg) = Φ.symm ⁻¹' (A : Set B.Alg) := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; simpa using hx
        · intro hy; exact ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩
      rw [heq]
      exact (StarSubalgebra.isClosed_topologicalClosure _).preimage
        (StarAlgEquiv.isometry Φ.symm).continuous
    have hadjC : StarAlgebra.adjoin ℂ (cuntzDir : Set CuntzAlg) ≤ AC := by
      rw [StarAlgebra.adjoin_le_iff]
      intro y hy
      refine ⟨Φ.symm y, StarSubalgebra.le_topologicalClosure _
        (StarAlgebra.subset_adjoin ℂ (D : Set B.Alg) ?_), Φ.apply_symm_apply y⟩
      change Φ (Φ.symm y) ∈ cuntzDir
      rwa [Φ.apply_symm_apply]
    have htopC := StarSubalgebra.topologicalClosure_minimal hadjC hAC_closed
    rw [cuntzDir_generated] at htopC
    rw [eq_top_iff]
    intro x _
    rcases htopC (show Φ x ∈ (⊤ : StarSubalgebra ℂ CuntzAlg) from trivial) with ⟨x', hx', hxx'⟩
    rwa [← Φ.injective hxx']
  exact ⟨D, Φ, ⟨hD_closed, hD_mul, hD_acyc, hD_gen⟩, fun _ ↦ Iff.rfl⟩

end BoundedSystem
