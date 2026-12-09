module

public import BoundedSystem.System
public import BoundedSystem.Propagator
public import BoundedSystem.RGFlow
public import BoundedSystem.UnifiedFieldTheory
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
- Every `BoundedSystem` is `*-algebra`-isomorphic to `cuntzModel`.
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

/-- `cuntzDir` is closed under multiplication. -/
theorem cuntzDir_mul_mem {x y : CuntzAlg} (hx : x ∈ cuntzDir) (hy : y ∈ cuntzDir) :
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

/-- `cuntzDir` topologically `*-generates` all of `CuntzAlg`. -/
theorem cuntzDir_generated :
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

/-- `cuntzDir` intersects the nonnegative cone of `CuntzAlg` trivially (`cuntzDir ∩ A₊ = {0}`). -/
theorem cuntzDir_inter_nonneg_eq_zero {x : CuntzAlg} (hx : x ∈ cuntzDir)
    (hpos : (0 : CuntzAlg) ≤ x) : x = 0 :=
  cuntzAlg_eq_zero_of_nonneg_of_diag_zero hpos (cuntzDir_inner_diag_eq_zero hx)

private theorem cuntzFlipAut_apply_s1 : cuntzFlipAut cuntzS1Alg = cuntzS2Alg :=
  Subtype.ext cuntzJ_conj_cuntzS1

private theorem cuntzFlipAut_apply_s2 : cuntzFlipAut cuntzS2Alg = cuntzS1Alg :=
  Subtype.ext cuntzJ_conj_cuntzS2

private theorem cuntzFlipAut_involutive (x : CuntzAlg) : cuntzFlipAut (cuntzFlipAut x) = x := by
  apply Subtype.ext
  change cuntzJ * (cuntzJ * (x : CuntzOp) * cuntzJ) * cuntzJ = (x : CuntzOp)
  rw [← mul_assoc, ← mul_assoc, cuntzJ_mul_cuntzJ, one_mul, mul_assoc, cuntzJ_mul_cuntzJ, mul_one]

private theorem continuous_cuntzFlipAut : Continuous (cuntzFlipAut : CuntzAlg → CuntzAlg) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

private theorem cuntzSignAut_apply_s1 : cuntzSignAut cuntzS1Alg = -cuntzS1Alg :=
  Subtype.ext cuntzK_conj_cuntzS1

private theorem cuntzSignAut_apply_s2 : cuntzSignAut cuntzS2Alg = -cuntzS2Alg :=
  Subtype.ext cuntzK_conj_cuntzS2

private theorem cuntzSignAut_involutive (x : CuntzAlg) : cuntzSignAut (cuntzSignAut x) = x := by
  apply Subtype.ext
  change cuntzK * (cuntzK * (x : CuntzOp) * cuntzK) * cuntzK = (x : CuntzOp)
  rw [← mul_assoc, ← mul_assoc, cuntzK_mul_cuntzK, one_mul, mul_assoc, cuntzK_mul_cuntzK, mul_one]

private theorem continuous_cuntzSignAut : Continuous (cuntzSignAut : CuntzAlg → CuntzAlg) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- Causal reversal `cuntzFlipAut` maps `cuntzDir` onto `star '' cuntzDir`. -/
theorem cuntzDir_flip_eq_star {x : CuntzAlg} :
    cuntzFlipAut x ∈ cuntzDir ↔ star x ∈ cuntzDir := by
  have hfwd : ∀ u ∈ cuntzDir, cuntzFlipAut (star u) ∈ cuntzDir := by
    let S : Submodule ℂ CuntzAlg :=
      { carrier := { u : CuntzAlg | cuntzFlipAut (star u) ∈ cuntzDir }
        add_mem' := fun {a b} ha hb ↦ by
          change cuntzFlipAut (star (a + b)) ∈ cuntzDir
          rw [star_add, map_add]
          exact cuntzDir.add_mem ha hb
        zero_mem' := by
          change cuntzFlipAut (star (0 : CuntzAlg)) ∈ cuntzDir
          rw [star_zero, map_zero]
          exact cuntzDir.zero_mem
        smul_mem' := fun c {a} ha ↦ by
          change cuntzFlipAut (star (c • a)) ∈ cuntzDir
          rw [star_smul, map_smul]
          exact cuntzDir.smul_mem (star c) ha }
    have hS_closed : IsClosed (S : Set CuntzAlg) :=
      cuntzDir_closed.preimage (continuous_cuntzFlipAut.comp continuous_star)
    have hle : cuntzDir ≤ S := by
      refine cuntzDir_le S hS_closed ?_ ?_ ?_
      · intro u hu
        change cuntzFlipAut (star (cuntzS1Alg * u * star cuntzS1Alg)) ∈ cuntzDir
        rw [star_mul, star_mul, star_star, map_mul, map_mul, map_star, map_star,
          cuntzFlipAut_apply_s1]
        simpa [mul_assoc, map_star] using cuntzDir_right_mem hu
      · intro u hu
        change cuntzFlipAut (star (cuntzS2Alg * u * star cuntzS2Alg)) ∈ cuntzDir
        rw [star_mul, star_mul, star_star, map_mul, map_mul, map_star, map_star,
          cuntzFlipAut_apply_s2]
        simpa [mul_assoc, map_star] using cuntzDir_left_mem hu
      · intro a
        change cuntzFlipAut (star (cuntzS1Alg * a * star cuntzS2Alg)) ∈ cuntzDir
        rw [star_mul, star_mul, star_star, map_mul, map_mul, map_star, map_star,
          cuntzFlipAut_apply_s1, cuntzFlipAut_apply_s2]
        simpa [mul_assoc, map_star] using cuntzDir_cross_mem (cuntzFlipAut (star a))
    exact fun u hu ↦ hle hu
  constructor
  · intro h
    have h1 := hfwd (cuntzFlipAut x) h
    rw [map_star, cuntzFlipAut_involutive] at h1
    exact h1
  · intro h
    exact hfwd (star x) h |> fun h1 ↦ by rwa [star_star] at h1

/-- Flux parity `cuntzSignAut` preserves `cuntzDir`. -/
theorem cuntzDir_signAut_mem {x : CuntzAlg} :
    cuntzSignAut x ∈ cuntzDir ↔ x ∈ cuntzDir := by
  have hfwd : ∀ u ∈ cuntzDir, cuntzSignAut u ∈ cuntzDir := by
    let S : Submodule ℂ CuntzAlg :=
      { carrier := { u : CuntzAlg | cuntzSignAut u ∈ cuntzDir }
        add_mem' := fun {a b} ha hb ↦ by
          change cuntzSignAut (a + b) ∈ cuntzDir
          rw [map_add]; exact cuntzDir.add_mem ha hb
        zero_mem' := by
          change cuntzSignAut (0 : CuntzAlg) ∈ cuntzDir
          rw [map_zero]; exact cuntzDir.zero_mem
        smul_mem' := fun c {a} ha ↦ by
          change cuntzSignAut (c • a) ∈ cuntzDir
          rw [map_smul]; exact cuntzDir.smul_mem c ha }
    have hS_closed : IsClosed (S : Set CuntzAlg) :=
      cuntzDir_closed.preimage continuous_cuntzSignAut
    have hle : cuntzDir ≤ S := by
      refine cuntzDir_le S hS_closed ?_ ?_ ?_
      · intro u hu
        change cuntzSignAut (cuntzS1Alg * u * star cuntzS1Alg) ∈ cuntzDir
        rw [map_mul, map_mul, map_star, cuntzSignAut_apply_s1, star_neg, neg_mul, mul_neg,
          neg_mul, neg_neg]
        exact cuntzDir_left_mem hu
      · intro u hu
        change cuntzSignAut (cuntzS2Alg * u * star cuntzS2Alg) ∈ cuntzDir
        rw [map_mul, map_mul, map_star, cuntzSignAut_apply_s2, star_neg, neg_mul, mul_neg,
          neg_mul, neg_neg]
        exact cuntzDir_right_mem hu
      · intro a
        change cuntzSignAut (cuntzS1Alg * a * star cuntzS2Alg) ∈ cuntzDir
        rw [map_mul, map_mul, map_star, cuntzSignAut_apply_s1, cuntzSignAut_apply_s2, star_neg,
          neg_mul, mul_neg, neg_mul, neg_neg]
        exact cuntzDir_cross_mem (cuntzSignAut a)
    exact fun u hu ↦ hle hu
  constructor
  · intro h
    have h1 := hfwd (cuntzSignAut x) h
    rwa [cuntzSignAut_involutive] at h1
  · exact hfwd x

/-- `cuntzDir` intersects `star '' cuntzDir` trivially. -/
theorem cuntzDir_inter_star_eq_zero {x : CuntzAlg} (hx : x ∈ cuntzDir) (hsx : star x ∈ cuntzDir) :
    x = 0 :=
  star_mul_self_eq_zero.mp
    (cuntzDir_inter_nonneg_eq_zero (cuntzDir_mul_mem hsx hx) (star_mul_self_nonneg x))

/-- On `cuntzDir`, `symGenOf x` vanishes if and only if `x = 0`. -/
theorem cuntzDir_symGenOf_eq_zero_iff {x : CuntzAlg} (hx : x ∈ cuntzDir) :
    symGenOf (B := cuntzModel) x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have hsx : star x ∈ cuntzDir := by
      have heq : star x = -x := eq_neg_of_add_eq_zero_right h0
      rw [heq]
      exact cuntzDir.neg_mem hx
    exact cuntzDir_inter_star_eq_zero hx hsx
  · intro h0
    rw [h0]
    change (0 : CuntzAlg) + star (0 : CuntzAlg) = 0
    simp

/-- On `cuntzDir`, `fluxGenOf x` vanishes if and only if `x = 0`. -/
theorem cuntzDir_fluxGenOf_eq_zero_iff {x : CuntzAlg} (hx : x ∈ cuntzDir) :
    fluxGenOf (B := cuntzModel) x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have hdiff : x - star x = 0 := (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    have hsx : star x ∈ cuntzDir := by
      rw [← sub_eq_zero.mp hdiff]
      exact hx
    exact cuntzDir_inter_star_eq_zero hx hsx
  · intro h0
    rw [h0]
    change Complex.I • ((0 : CuntzAlg) - star (0 : CuntzAlg)) = 0
    simp

/-- For any `f ∈ cuntzDir` with `‖f‖ < 1`, the scattering part
`dirPropagator (B := cuntzModel) f - 1` lies in `cuntzDir`. -/
theorem dirPropagator_retarded_support {f : CuntzAlg} (hf : f ∈ cuntzDir) (hnorm : ‖f‖ < 1) :
    (dirPropagator (B := cuntzModel) f : CuntzAlg) - 1 ∈ cuntzDir := by
  suffices hgoal : Ring.inverse ((1 : CuntzAlg) - f) - (1 : CuntzAlg) ∈ cuntzDir from hgoal
  have hsumm : Summable fun n : ℕ ↦ f ^ n :=
    Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (norm_nonneg f) hnorm)
      (by
        rw [Nat.cofinite_eq_atTop]
        exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ norm_pow_le' f hn⟩)
  have hshift : ∑' n : ℕ, f ^ n = 1 + ∑' n : ℕ, f ^ (n + 1) := by
    rw [hsumm.tsum_eq_zero_add, pow_zero]
  have hmul : (1 - f) * (∑' n : ℕ, f ^ n) = 1 := by
    rw [sub_mul, one_mul, ← hsumm.tsum_mul_left]
    have hpow : (∑' n : ℕ, f * f ^ n) = ∑' n : ℕ, f ^ (n + 1) := by
      congr 1; ext n; rw [pow_succ']
    rw [hpow, hshift, add_sub_cancel_right]
  have hu : ((Units.oneSub f hnorm : CuntzAlgˣ) : CuntzAlg) = 1 - f := rfl
  have hinv_left : Ring.inverse (1 - f) * (1 - f) = 1 := by
    rw [← hu, Ring.inverse_unit, Units.inv_mul]
  have hinv : Ring.inverse (1 - f) = ∑' n : ℕ, f ^ n := by
    calc Ring.inverse (1 - f)
        = Ring.inverse (1 - f) * ((1 - f) * ∑' n : ℕ, f ^ n) := by rw [hmul, mul_one]
      _ = (Ring.inverse (1 - f) * (1 - f)) * ∑' n : ℕ, f ^ n := by rw [mul_assoc]
      _ = ∑' n : ℕ, f ^ n := by rw [hinv_left, one_mul]
  have hsub : Ring.inverse (1 - f) - 1 = ∑' n : ℕ, f ^ (n + 1) := by
    rw [hinv, hshift, add_sub_cancel_left]
  rw [hsub]
  have hpow : ∀ n : ℕ, f ^ (n + 1) ∈ cuntzDir := by
    intro n
    induction n with
    | zero => simpa using hf
    | succ k ih => rw [pow_succ]; exact cuntzDir_mul_mem ih hf
  have hsumm1 : Summable fun n : ℕ ↦ f ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hsumm
  have htend : Filter.Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, f ^ (n + 1))
      Filter.atTop (nhds (∑' n : ℕ, f ^ (n + 1))) :=
    hsumm1.hasSum
  exact cuntzDir_closed.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun s ↦ cuntzDir.sum_mem fun n _ ↦ hpow n)

/-- For any `f ∈ cuntzDir` with `‖f‖ < 1`, `starCausalPropagator (B := cuntzModel) f` vanishes if
and only if `f = 0`. -/
theorem cuntzDir_starCausalPropagator_eq_zero_iff {f : CuntzAlg} (hf : f ∈ cuntzDir)
    (hnorm : ‖f‖ < 1) :
    starCausalPropagator (B := cuntzModel) f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    let p : CuntzAlg := dirPropagator (B := cuntzModel) f
    let g : CuntzAlg := p - 1
    have hg : g ∈ cuntzDir := dirPropagator_retarded_support hf hnorm
    have hg_eq : star g = g := by
      have h1 : p = star p := sub_eq_zero.mp h0
      dsimp only [g]
      rw [star_sub, star_one, ← h1]
    have hg0 : g = 0 := cuntzDir_inter_star_eq_zero hg (by rwa [hg_eq])
    have hprop1 : p = 1 := sub_eq_zero.mp hg0
    have hu : ((Units.oneSub f hnorm : CuntzAlgˣ) : CuntzAlg) = 1 - f := rfl
    have hmul : (1 - f) * p = 1 := by
      change (1 - f) * Ring.inverse (1 - f) = 1
      rw [← hu, Ring.inverse_unit, Units.mul_inv]
    rw [hprop1, mul_one] at hmul
    exact sub_eq_self.mp hmul
  · intro h0
    rw [h0]
    change (dirPropagator (B := cuntzModel) 0 : CuntzAlg) -
      star (dirPropagator (B := cuntzModel) 0 : CuntzAlg) = 0
    have hz : (dirPropagator (B := cuntzModel) 0 : CuntzAlg) = 1 :=
      dirPropagator_zero (B := cuntzModel)
    rw [hz]
    simp

/-- For any `f ∈ cuntzDir` with `‖f‖ < 1`, `starHermitianCausalOp (B := cuntzModel) f` vanishes if
and only if `f = 0`. -/
theorem cuntzDir_starHermitianCausalOp_eq_zero_iff {f : CuntzAlg} (hf : f ∈ cuntzDir)
    (hnorm : ‖f‖ < 1) :
    starHermitianCausalOp (B := cuntzModel) f = 0 ↔ f = 0 := by
  rw [← cuntzDir_starCausalPropagator_eq_zero_iff hf hnorm]
  unfold starHermitianCausalOp
  constructor
  · intro h; exact (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  · intro h; rw [h, smul_zero]

/-- The circle gauge action on `CuntzAlg` preserves `cuntzDir` for every `z : Circle`, generalizing
`cuntzDir_signAut_mem` (`z = -1`). -/
theorem exists_cuntzModel_gaugeAction_preserves_dir :
    ∃ γ : Circle → (CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg),
      (∀ z : Circle, γ z cuntzS1Alg = (z : ℂ) • cuntzS1Alg) ∧
      (∀ z : Circle, γ z cuntzS2Alg = (z : ℂ) • cuntzS2Alg) ∧
      γ 1 = StarAlgEquiv.refl ℂ CuntzAlg ∧
      (∀ z₁ z₂ : Circle, γ (z₁ * z₂) = (γ z₁).trans (γ z₂)) ∧
      γ (-1) = cuntzSignAut ∧
      (∀ (z : Circle) (x : CuntzAlg), γ z x ∈ cuntzDir ↔ x ∈ cuntzDir) := by
  have hgenC' : ∀ S : StarSubalgebra ℂ CuntzAlg, IsClosed (S : Set CuntzAlg) →
      cuntzS1Alg ∈ S → cuntzS2Alg ∈ S → ∀ y : CuntzAlg, y ∈ S := by
    intro S hS ht1' ht2' y
    have hadj : StarAlgebra.adjoin ℂ ({cuntzS1Alg, cuntzS2Alg} : Set CuntzAlg) ≤ S := by
      rw [StarAlgebra.adjoin_le_iff]; rintro z (rfl | rfl) <;> assumption
    have hcl := StarSubalgebra.topologicalClosure_minimal hadj hS
    rw [cuntzAlg_topClosure_adjoin] at hcl
    exact hcl trivial
  obtain ⟨γ, hγ_gen, hγ_one, hγ_mul⟩ :=
    exists_cuntz_gaugeAction cuntzS1Alg_star_mul cuntzS2Alg_star_mul cuntzAlg_range_add hgenC'
  have hfwd : ∀ (z : Circle) (u : CuntzAlg), u ∈ cuntzDir → γ z u ∈ cuntzDir := by
    intro z
    let S : Submodule ℂ CuntzAlg :=
      { carrier := { u : CuntzAlg | γ z u ∈ cuntzDir }
        add_mem' := fun {a b} ha hb ↦ by
          change γ z (a + b) ∈ cuntzDir
          rw [map_add]; exact cuntzDir.add_mem ha hb
        zero_mem' := by
          change γ z (0 : CuntzAlg) ∈ cuntzDir
          rw [map_zero]; exact cuntzDir.zero_mem
        smul_mem' := fun c {a} ha ↦ by
          change γ z (c • a) ∈ cuntzDir
          rw [map_smul]; exact cuntzDir.smul_mem c ha }
    have hcont : Continuous (γ z) :=
      (starAlgHomCLM (B := cuntzModel) (γ z).toStarAlgHom).continuous
    have hS_closed : IsClosed (S : Set CuntzAlg) := cuntzDir_closed.preimage hcont
    have hzz : (z : ℂ) * star (z : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj]
      norm_cast
      simp
    have hle : cuntzDir ≤ S := by
      refine cuntzDir_le S hS_closed ?_ ?_ ?_
      · intro u hu
        change γ z (cuntzS1Alg * u * star cuntzS1Alg) ∈ cuntzDir
        rw [map_mul, map_mul, map_star, (hγ_gen z).1, star_smul, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul, hzz, one_smul]
        exact cuntzDir_left_mem hu
      · intro u hu
        change γ z (cuntzS2Alg * u * star cuntzS2Alg) ∈ cuntzDir
        rw [map_mul, map_mul, map_star, (hγ_gen z).2, star_smul, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul, hzz, one_smul]
        exact cuntzDir_right_mem hu
      · intro a
        change γ z (cuntzS1Alg * a * star cuntzS2Alg) ∈ cuntzDir
        rw [map_mul, map_mul, map_star, (hγ_gen z).1, (hγ_gen z).2, star_smul, smul_mul_assoc,
          smul_mul_assoc, mul_smul_comm, smul_smul, hzz, one_smul]
        exact cuntzDir_cross_mem (γ z a)
    exact fun u hu ↦ hle hu
  have hneg1 : γ (-1) = cuntzSignAut := by
    let E : StarSubalgebra ℂ CuntzAlg :=
      StarAlgHom.equalizer (γ (-1)).toStarAlgHom cuntzSignAut.toStarAlgHom
    have hE_closed : IsClosed (E : Set CuntzAlg) := by
      have hcl : IsClosed {x : CuntzAlg |
          ((γ (-1) x : CuntzAlg) : CuntzHilb →L[ℂ] CuntzHilb) =
            ((cuntzSignAut x : CuntzAlg) : CuntzHilb →L[ℂ] CuntzHilb)} :=
        isClosed_eq
          (continuous_subtype_val.comp
            (starAlgHomCLM (B := cuntzModel) (γ (-1)).toStarAlgHom).continuous)
          (continuous_subtype_val.comp continuous_cuntzSignAut)
      convert hcl using 1
      ext x
      exact Subtype.ext_iff
    have hs1E : cuntzS1Alg ∈ E := by
      change γ (-1) cuntzS1Alg = cuntzSignAut cuntzS1Alg
      rw [(hγ_gen (-1)).1, cuntzSignAut_apply_s1]
      simp
    have hs2E : cuntzS2Alg ∈ E := by
      change γ (-1) cuntzS2Alg = cuntzSignAut cuntzS2Alg
      rw [(hγ_gen (-1)).2, cuntzSignAut_apply_s2]
      simp
    exact StarAlgEquiv.ext fun x ↦ hgenC' E hE_closed hs1E hs2E x
  refine ⟨γ, fun z ↦ (hγ_gen z).1, fun z ↦ (hγ_gen z).2, hγ_one, hγ_mul, hneg1,
    fun z x ↦ ⟨fun h ↦ ?_, hfwd z x⟩⟩
  have hback := hfwd z⁻¹ (γ z x) h
  have hmul : γ z⁻¹ (γ z x) = x := by
    have htr := congrArg (fun Φ : CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg ↦ Φ x) (hγ_mul z z⁻¹)
    rw [mul_inv_cancel, hγ_one] at htr
    exact htr.symm
  rwa [hmul] at hback

/-- Orthogonality of the two spatial Cuntz generators (`star cuntzS1Alg * cuntzS2Alg = 0`). -/
theorem cuntzS1Alg_star_mul_s2 : star cuntzS1Alg * cuntzS2Alg = 0 := by
  have hsq : star (star cuntzS1Alg * cuntzS2Alg) * (star cuntzS1Alg * cuntzS2Alg) = 0 := by
    have hP1 : cuntzS1Alg * star cuntzS1Alg = 1 - cuntzS2Alg * star cuntzS2Alg :=
      eq_sub_of_add_eq cuntzAlg_range_add
    calc star (star cuntzS1Alg * cuntzS2Alg) * (star cuntzS1Alg * cuntzS2Alg)
        = star cuntzS2Alg * (cuntzS1Alg * star cuntzS1Alg) * cuntzS2Alg := by
            simp only [star_mul, star_star, mul_assoc]
      _ = star cuntzS2Alg * (1 - cuntzS2Alg * star cuntzS2Alg) * cuntzS2Alg := by rw [hP1]
      _ = star cuntzS2Alg * cuntzS2Alg -
            (star cuntzS2Alg * cuntzS2Alg) * (star cuntzS2Alg * cuntzS2Alg) := by
            rw [mul_sub, sub_mul, mul_one]; simp only [mul_assoc]
      _ = 0 := by rw [cuntzS2Alg_star_mul, mul_one, sub_self]
  exact star_mul_self_eq_zero.mp hsq

/-- The canonical non-surjective shift `*-endomorphism` `x ↦ s₁ x s₁* + s₂ x s₂*` on `CuntzAlg`. -/
noncomputable def cuntzShift : CuntzAlg →⋆ₐ[ℂ] CuntzAlg where
  toFun x := cuntzS1Alg * x * star cuntzS1Alg + cuntzS2Alg * x * star cuntzS2Alg
  map_one' := by rw [mul_one, mul_one]; exact cuntzAlg_range_add
  map_mul' x y := by
    have h12 : star cuntzS1Alg * cuntzS2Alg = 0 := cuntzS1Alg_star_mul_s2
    have h21 : star cuntzS2Alg * cuntzS1Alg = 0 := by
      have h := congrArg star h12
      simpa only [star_mul, star_star, star_zero] using h
    have hc1 : (cuntzS1Alg * x * star cuntzS1Alg) * (cuntzS2Alg * y * star cuntzS2Alg) = 0 := by
      calc (cuntzS1Alg * x * star cuntzS1Alg) * (cuntzS2Alg * y * star cuntzS2Alg)
          = cuntzS1Alg * x * (star cuntzS1Alg * cuntzS2Alg) * y * star cuntzS2Alg := by
              simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
    have hc2 : (cuntzS2Alg * x * star cuntzS2Alg) * (cuntzS1Alg * y * star cuntzS1Alg) = 0 := by
      calc (cuntzS2Alg * x * star cuntzS2Alg) * (cuntzS1Alg * y * star cuntzS1Alg)
          = cuntzS2Alg * x * (star cuntzS2Alg * cuntzS1Alg) * y * star cuntzS1Alg := by
              simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
    have hd1 : (cuntzS1Alg * x * star cuntzS1Alg) * (cuntzS1Alg * y * star cuntzS1Alg) =
        cuntzS1Alg * (x * y) * star cuntzS1Alg := by
      calc (cuntzS1Alg * x * star cuntzS1Alg) * (cuntzS1Alg * y * star cuntzS1Alg)
          = cuntzS1Alg * x * (star cuntzS1Alg * cuntzS1Alg) * y * star cuntzS1Alg := by
              simp only [mul_assoc]
        _ = cuntzS1Alg * (x * y) * star cuntzS1Alg := by
              rw [cuntzS1Alg_star_mul, mul_one]; simp only [mul_assoc]
    have hd2 : (cuntzS2Alg * x * star cuntzS2Alg) * (cuntzS2Alg * y * star cuntzS2Alg) =
        cuntzS2Alg * (x * y) * star cuntzS2Alg := by
      calc (cuntzS2Alg * x * star cuntzS2Alg) * (cuntzS2Alg * y * star cuntzS2Alg)
          = cuntzS2Alg * x * (star cuntzS2Alg * cuntzS2Alg) * y * star cuntzS2Alg := by
              simp only [mul_assoc]
        _ = cuntzS2Alg * (x * y) * star cuntzS2Alg := by
              rw [cuntzS2Alg_star_mul, mul_one]; simp only [mul_assoc]
    rw [add_mul, mul_add, mul_add, hc1, hc2, hd1, hd2, add_zero, zero_add]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]; abel
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, ← smul_add, mul_one, mul_one, cuntzAlg_range_add]
  map_star' x := by simp only [star_add, star_mul, star_star, mul_assoc]

/-- `cuntzShift` is not surjective, `cuntzS1Alg * star cuntzS2Alg` is not in its range. -/
theorem cuntzShift_not_surjective : ¬ Function.Surjective cuntzShift := by
  intro hsurj
  rcases hsurj (cuntzS1Alg * star cuntzS2Alg) with ⟨x, hx⟩
  have hkill : star cuntzS1Alg * (cuntzShift x * cuntzS2Alg) = 0 := by
    change star cuntzS1Alg *
        ((cuntzS1Alg * x * star cuntzS1Alg + cuntzS2Alg * x * star cuntzS2Alg) * cuntzS2Alg) = 0
    rw [add_mul, mul_add]
    have ha : star cuntzS1Alg * (cuntzS1Alg * x * star cuntzS1Alg * cuntzS2Alg) = 0 := by
      calc star cuntzS1Alg * (cuntzS1Alg * x * star cuntzS1Alg * cuntzS2Alg)
          = (star cuntzS1Alg * cuntzS1Alg) * x * (star cuntzS1Alg * cuntzS2Alg) := by
              simp only [mul_assoc]
        _ = 0 := by rw [cuntzS1Alg_star_mul_s2, mul_zero]
    have hb : star cuntzS1Alg * (cuntzS2Alg * x * star cuntzS2Alg * cuntzS2Alg) = 0 := by
      calc star cuntzS1Alg * (cuntzS2Alg * x * star cuntzS2Alg * cuntzS2Alg)
          = (star cuntzS1Alg * cuntzS2Alg) * (x * star cuntzS2Alg * cuntzS2Alg) := by
              simp only [mul_assoc]
        _ = 0 := by rw [cuntzS1Alg_star_mul_s2, zero_mul]
    rw [ha, hb, add_zero]
  rw [hx] at hkill
  have h1eq : star cuntzS1Alg * (cuntzS1Alg * star cuntzS2Alg * cuntzS2Alg) = 1 := by
    calc star cuntzS1Alg * (cuntzS1Alg * star cuntzS2Alg * cuntzS2Alg)
        = (star cuntzS1Alg * cuntzS1Alg) * (star cuntzS2Alg * cuntzS2Alg) := by
            simp only [mul_assoc]
      _ = 1 := by rw [cuntzS1Alg_star_mul, cuntzS2Alg_star_mul, mul_one]
  exact one_ne_zero (h1eq.symm.trans hkill)

/-- The directed step `e = cuntzS1Alg * star cuntzS2Alg` lies in `cuntzDir`, is not fixed by
`cuntzShift`, and has nonzero RG beta-function `rgBeta cuntzShift (leftMulCLM e) ≠ 0`. -/
theorem cuntzDir_retarded_rg_running :
    cuntzS1Alg * star cuntzS2Alg ∈ cuntzDir ∧
      cuntzShift (cuntzS1Alg * star cuntzS2Alg) ≠ cuntzS1Alg * star cuntzS2Alg ∧
      rgBeta (B := cuntzModel) cuntzShift
        (leftMulCLM (B := cuntzModel) (cuntzS1Alg * star cuntzS2Alg)) ≠ 0 := by
  have he_mem : cuntzS1Alg * star cuntzS2Alg ∈ cuntzDir := by
    simpa [mul_one] using cuntzDir_cross_mem (1 : CuntzAlg)
  have hne : cuntzShift (cuntzS1Alg * star cuntzS2Alg) ≠ cuntzS1Alg * star cuntzS2Alg := by
    intro heq
    have hkill : star cuntzS1Alg *
        (cuntzShift (cuntzS1Alg * star cuntzS2Alg) * cuntzS2Alg) = 0 := by
      change star cuntzS1Alg *
          ((cuntzS1Alg * (cuntzS1Alg * star cuntzS2Alg) * star cuntzS1Alg +
            cuntzS2Alg * (cuntzS1Alg * star cuntzS2Alg) * star cuntzS2Alg) * cuntzS2Alg) = 0
      rw [add_mul, mul_add]
      have ha : star cuntzS1Alg *
          (cuntzS1Alg * (cuntzS1Alg * star cuntzS2Alg) * star cuntzS1Alg * cuntzS2Alg) = 0 := by
        calc star cuntzS1Alg *
            (cuntzS1Alg * (cuntzS1Alg * star cuntzS2Alg) * star cuntzS1Alg * cuntzS2Alg)
            = (star cuntzS1Alg * cuntzS1Alg) * (cuntzS1Alg * star cuntzS2Alg) *
                (star cuntzS1Alg * cuntzS2Alg) := by simp only [mul_assoc]
          _ = 0 := by rw [cuntzS1Alg_star_mul_s2, mul_zero]
      have hb : star cuntzS1Alg *
          (cuntzS2Alg * (cuntzS1Alg * star cuntzS2Alg) * star cuntzS2Alg * cuntzS2Alg) = 0 := by
        calc star cuntzS1Alg *
            (cuntzS2Alg * (cuntzS1Alg * star cuntzS2Alg) * star cuntzS2Alg * cuntzS2Alg)
            = (star cuntzS1Alg * cuntzS2Alg) *
                ((cuntzS1Alg * star cuntzS2Alg) * star cuntzS2Alg * cuntzS2Alg) := by
                simp only [mul_assoc]
          _ = 0 := by rw [cuntzS1Alg_star_mul_s2, zero_mul]
      rw [ha, hb, add_zero]
    rw [heq] at hkill
    have h1eq : star cuntzS1Alg * (cuntzS1Alg * star cuntzS2Alg * cuntzS2Alg) = 1 := by
      calc star cuntzS1Alg * (cuntzS1Alg * star cuntzS2Alg * cuntzS2Alg)
          = (star cuntzS1Alg * cuntzS1Alg) * (star cuntzS2Alg * cuntzS2Alg) := by
              simp only [mul_assoc]
        _ = 1 := by rw [cuntzS1Alg_star_mul, cuntzS2Alg_star_mul, mul_one]
    exact one_ne_zero (h1eq.symm.trans hkill)
  have hbeta : rgBeta (B := cuntzModel) cuntzShift
      (leftMulCLM (B := cuntzModel) (cuntzS1Alg * star cuntzS2Alg)) ≠ 0 := by
    intro h0
    have hfix := (rgBeta_leftMulCLM_eq_zero_iff (B := cuntzModel) cuntzShift
      (cuntzS1Alg * star cuntzS2Alg)).mp h0
    exact hne hfix
  exact ⟨he_mem, hne, hbeta⟩

/-- On `cuntzModel`, the global Cuntz-frame coupled nonlinear Krein Yang-Mills equation over
`(cuntzS1Alg, cuntzS2Alg)` admits a nonzero stationary null solution `(u, a)` whose curvature
`F = adOp u a` lies in the retarded causal cone `cuntzDir`, satisfies both coupled Krein field
equations while failing both Euclidean KMS equations, exhibits RG running and positive grading
inverse metric, whereas the same Krein pairing is nonzero (`1 / 2`) on the retarded cone generator
`f = cuntzS1Alg * star cuntzS2Alg ∈ cuntzDir`. -/
theorem cuntzDir_krein_ym_retarded_null_solution :
    let αs : cuntzModel.Alg →⋆ₐ[ℂ] cuntzModel.Alg := cuntzShift
    let Φ : cuntzModel.Alg ≃⋆ₐ[ℂ] cuntzModel.Alg := cuntzSignAut
    let L : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
      starAlgHomCLM (B := cuntzModel) Φ.toStarAlgHom - 1
    let s₁ : cuntzModel.Alg := cuntzS1Alg
    let s₂ : cuntzModel.Alg := cuntzS2Alg
    ∃ (ω : StrongDual ℂ cuntzModel.Alg) (σ : cuntzModel.Alg →ₗ[ℂ] cuntzModel.Alg)
      (u a f : cuntzModel.Alg),
      ω 1 = 1 ∧
      ω.comp (starAlgHomCLM (B := cuntzModel) αs) = ω ∧
      ω.comp (starAlgHomCLM (B := cuntzModel) Φ.toStarAlgHom) = ω ∧
      σ 1 = 1 ∧
      (f : CuntzAlg) ∈ cuntzDir ∧
      ω (star f * Φ f) = (2 : ℂ)⁻¹ ∧
      (adOp (B := cuntzModel) u a : CuntzAlg) ∈ cuntzDir ∧
      fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
        (leftMulCLM (B := cuntzModel) a) ≠ 0 ∧
      IsKreinAdjoint (B := cuntzModel) ω Φ
        (adOp (B := cuntzModel) u) (kmsAdOp (B := cuntzModel) σ (Φ u)) ∧
      IsKreinAdjoint (B := cuntzModel) ω Φ
        (adOp (B := cuntzModel) a) (kmsAdOp (B := cuntzModel) σ (Φ a)) ∧
      kmsAdOp (B := cuntzModel) σ (Φ u) (adOp (B := cuntzModel) u a) = 0 ∧
      kmsAdOp (B := cuntzModel) σ (Φ a) (adOp (B := cuntzModel) u a) = 0 ∧
      (∀ k h : cuntzModel.Alg,
        (ω (star (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
              (leftMulCLM (B := cuntzModel) a) s₁) *
            Φ ((fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) k)
                  (leftMulCLM (B := cuntzModel) a) +
                fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
                  (leftMulCLM (B := cuntzModel) h)) s₁)) +
          ω (star (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
              (leftMulCLM (B := cuntzModel) a) s₂) *
            Φ ((fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) k)
                  (leftMulCLM (B := cuntzModel) a) +
                fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
                  (leftMulCLM (B := cuntzModel) h)) s₂))) +
        (ω (star ((fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) k)
                  (leftMulCLM (B := cuntzModel) a) +
                fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
                  (leftMulCLM (B := cuntzModel) h)) s₁) *
            Φ (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
              (leftMulCLM (B := cuntzModel) a) s₁)) +
          ω (star ((fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) k)
                  (leftMulCLM (B := cuntzModel) a) +
                fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
                  (leftMulCLM (B := cuntzModel) h)) s₂) *
            Φ (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
              (leftMulCLM (B := cuntzModel) a) s₂))) = 0) ∧
      ω (star (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
            (leftMulCLM (B := cuntzModel) a) s₁) *
          Φ (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
            (leftMulCLM (B := cuntzModel) a) s₁)) +
        ω (star (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
            (leftMulCLM (B := cuntzModel) a) s₂) *
          Φ (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
            (leftMulCLM (B := cuntzModel) a) s₂)) = 0 ∧
      kmsAdOp (B := cuntzModel) σ u (adOp (B := cuntzModel) u a) ≠ 0 ∧
      kmsAdOp (B := cuntzModel) σ a (adOp (B := cuntzModel) u a) ≠ 0 ∧
      rgBeta (B := cuntzModel) αs
        (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
          (leftMulCLM (B := cuntzModel) a)) ≠ 0 ∧
      (0 : cuntzModel.Alg) ≤ invMetricOp (B := cuntzModel) L (adOp (B := cuntzModel) u a) ∧
      ω (invMetricOp (B := cuntzModel) L (adOp (B := cuntzModel) u a)) ≠ 0 := by
  intro αs Φ L s₁ s₂
  have hgenC' : ∀ S : StarSubalgebra ℂ CuntzAlg, IsClosed (S : Set CuntzAlg) →
      cuntzS1Alg ∈ S → cuntzS2Alg ∈ S → ∀ y : CuntzAlg, y ∈ S := by
    intro S hS ht1' ht2' y
    have hadj : StarAlgebra.adjoin ℂ ({cuntzS1Alg, cuntzS2Alg} : Set CuntzAlg) ≤ S := by
      rw [StarAlgebra.adjoin_le_iff]; rintro z (rfl | rfl) <;> assumption
    have hcl := StarSubalgebra.topologicalClosure_minimal hadj hS
    rw [cuntzAlg_topClosure_adjoin] at hcl
    exact hcl trivial
  rcases cuntzModel.exists_cuntzFrame_coupled_krein_data with
    ⟨ω₀, α₀, Φ₀, σ₀, x₀, G₁, G₂, U₀, A₀, _, _, _, M, hG1, _, _, _, hω0_1, hω0_α0, _, hω0_Φ0,
      hΦ0_G1, hΦ0_G2, hσ0_1, hω0_eq, hω0_pos, hkms0_1, hkms0_2, hσ0_s1, hσ0_s2, hkms0_u, hΦ0σ0_u,
      hkms0_a, hΦ0σ0_a, _, _, _, _, hF0_factor, hα0_eq, huniv, hF0_ne, hkrein0_u, hkrein0_a, _,
      hα0F_ne, hω0_all⟩
  let T₁ : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
    (leftMulCLM (B := cuntzModel) s₁).comp ((leftMulCLM (B := cuntzModel) (star (G₁ x₀))).comp G₁)
  let T₂ : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
    (leftMulCLM (B := cuntzModel) s₂).comp ((leftMulCLM (B := cuntzModel) (star (G₁ x₀))).comp G₁)
  have hT1x : T₁ x₀ = s₁ := by change s₁ * (star (G₁ x₀) * G₁ x₀) = s₁; rw [hG1, mul_one]
  have hT2x : T₂ x₀ = s₂ := by change s₂ * (star (G₁ x₀) * G₁ x₀) = s₂; rw [hG1, mul_one]
  obtain ⟨α, hα1, hα2⟩ := huniv T₁ T₂ (by rw [hT1x]; exact cuntzS1Alg_star_mul)
    (by rw [hT2x]; exact cuntzS2Alg_star_mul) (by rw [hT1x, hT2x]; exact cuntzAlg_range_add)
  rw [hT1x] at hα1
  rw [hT2x] at hα2
  have hα_inj : Function.Injective α := cuntzModel.starAlgHom_injective α
  have hα_norm : ∀ y : CuntzAlg, ‖α y‖ = ‖y‖ :=
    cuntz_starAlgHom_norm_map cuntzS1Alg_star_mul cuntzS2Alg_star_mul cuntzAlg_range_add hgenC' α
  have hα_iso : Isometry (α : CuntzAlg → CuntzAlg) :=
    AddMonoidHomClass.isometry_of_norm α hα_norm
  let α' : CuntzAlg →⋆ₐ[ℂ] CuntzAlg := α
  have hα_range_closed : IsClosed (α'.range : Set CuntzAlg) := by
    have hset : (α'.range : Set CuntzAlg) = Set.range α' := rfl
    rw [hset]
    exact hα_iso.isClosedEmbedding.isClosed_range
  have hα_surj : Function.Surjective α := fun y ↦
    hgenC' α'.range hα_range_closed ⟨G₁ x₀, hα1⟩ ⟨G₂ x₀, hα2⟩ y
  let Ψ : cuntzModel.Alg ≃⋆ₐ[ℂ] cuntzModel.Alg := StarAlgEquiv.ofBijective α ⟨hα_inj, hα_surj⟩
  have hΨG1 : Ψ (G₁ x₀) = s₁ := hα1
  have hΨG2 : Ψ (G₂ x₀) = s₂ := hα2
  have hΨs1 : Ψ.symm s₁ = G₁ x₀ := by rw [← hΨG1, Ψ.symm_apply_apply]
  have hΨs2 : Ψ.symm s₂ = G₂ x₀ := by rw [← hΨG2, Ψ.symm_apply_apply]
  have hΦ_eq : ∀ y : cuntzModel.Alg, Ψ (Φ₀ (Ψ.symm y)) = Φ y := by
    let Φ' : CuntzAlg →⋆ₐ[ℂ] CuntzAlg :=
      Ψ.toStarAlgHom.comp (Φ₀.toStarAlgHom.comp Ψ.symm.toStarAlgHom)
    have hcont' : Continuous Φ' := (starAlgHomCLM (B := cuntzModel) Φ').continuous
    have heq_closed : IsClosed ((StarAlgHom.equalizer Φ' cuntzSignAut.toStarAlgHom :
        StarSubalgebra ℂ CuntzAlg) : Set CuntzAlg) :=
      isClosed_eq hcont' continuous_cuntzSignAut
    have hs1_eq : Φ' cuntzS1Alg = cuntzSignAut cuntzS1Alg := by
      change Ψ (Φ₀ (Ψ.symm s₁)) = cuntzSignAut cuntzS1Alg
      rw [hΨs1, hΦ0_G1, map_neg, hΨG1, cuntzSignAut_apply_s1]; rfl
    have hs2_eq : Φ' cuntzS2Alg = cuntzSignAut cuntzS2Alg := by
      change Ψ (Φ₀ (Ψ.symm s₂)) = cuntzSignAut cuntzS2Alg
      rw [hΨs2, hΦ0_G2, map_neg, hΨG2, cuntzSignAut_apply_s2]; rfl
    exact fun y ↦ hgenC' (StarAlgHom.equalizer Φ' cuntzSignAut.toStarAlgHom) heq_closed
      hs1_eq hs2_eq y
  have hΦ0_conj : ∀ y : cuntzModel.Alg, Φ₀ y = Ψ.symm (Φ (Ψ y)) := fun y ↦ by
    have h := hΦ_eq (Ψ y)
    rw [Ψ.symm_apply_apply] at h
    exact (Ψ.symm_apply_eq.mpr h.symm).symm
  let ω : StrongDual ℂ cuntzModel.Alg :=
    ω₀.comp (starAlgHomCLM (B := cuntzModel) Ψ.symm.toStarAlgHom)
  let σ : cuntzModel.Alg →ₗ[ℂ] cuntzModel.Alg :=
    (Ψ.toAlgEquiv.toLinearMap.comp σ₀).comp Ψ.symm.toAlgEquiv.toLinearMap
  let u : cuntzModel.Alg := Ψ (U₀ x₀)
  let a : cuntzModel.Alg := Ψ (A₀ x₀)
  let f : cuntzModel.Alg := s₁ * star s₂
  have hω1 : ω 1 = 1 := by change ω₀ (Ψ.symm 1) = 1; rw [map_one, hω0_1]
  have hΦsymm : Φ.symm = Φ :=
    StarAlgEquiv.ext fun y ↦ cuntzSignAut.symm_apply_eq.mpr (cuntzSignAut_involutive y).symm
  have hωΦ : ω.comp (starAlgHomCLM (B := cuntzModel) Φ.toStarAlgHom) = ω := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change ω₀ (Ψ.symm (Φ y)) = ω₀ (Ψ.symm y)
    have h1 : Ψ.symm (Φ y) = Φ₀ (Ψ.symm y) := by
      have h := hΦ0_conj (Ψ.symm y)
      rw [Ψ.apply_symm_apply] at h
      exact h.symm
    rw [h1]
    exact congrArg (fun T : StrongDual ℂ cuntzModel.Alg ↦ T (Ψ.symm y)) hω0_Φ0
  have hσ1 : σ 1 = 1 := by change Ψ (σ₀ (Ψ.symm 1)) = 1; rw [map_one, hσ0_1, map_one]
  have hf_dir : (f : CuntzAlg) ∈ cuntzDir := by
    have h1 : (f : CuntzAlg) = cuntzS1Alg * (1 : CuntzAlg) * star cuntzS2Alg := by
      change cuntzS1Alg * star cuntzS2Alg = cuntzS1Alg * 1 * star cuntzS2Alg; rw [mul_one]
    rw [h1]
    exact cuntzDir_cross_mem (1 : CuntzAlg)
  have hω_eq : ω (s₁ * star s₁) = ω (s₂ * star s₂) := by
    change ω₀ (Ψ.symm (s₁ * star s₁)) = ω₀ (Ψ.symm (s₂ * star s₂))
    rw [map_mul Ψ.symm, map_star Ψ.symm, map_mul Ψ.symm, map_star Ψ.symm, hΨs1, hΨs2, hω0_eq]
  have hω_pos : (0 : ℂ) < ω (s₁ * star s₁) := by
    change (0 : ℂ) < ω₀ (Ψ.symm (s₁ * star s₁))
    rw [map_mul Ψ.symm, map_star Ψ.symm, hΨs1]
    exact hω0_pos
  have hf_val : ω (star f * Φ f) = (2 : ℂ)⁻¹ := by
    have hΦf : Φ f = f := by
      change cuntzSignAut (cuntzS1Alg * star cuntzS2Alg) = cuntzS1Alg * star cuntzS2Alg
      rw [map_mul, map_star, cuntzSignAut_apply_s1, cuntzSignAut_apply_s2, star_neg, neg_mul_neg]
    have hsf : star f * Φ f = s₂ * star s₂ := by
      rw [hΦf]
      dsimp only [f]
      rw [star_mul, star_star]
      calc s₂ * star s₁ * (s₁ * star s₂)
          = s₂ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
        _ = s₂ * star s₂ := by
            have h1 : star s₁ * s₁ = 1 := cuntzS1Alg_star_mul
            rw [h1, mul_one]
    have hω_sum : ω (s₁ * star s₁) + ω (s₂ * star s₂) = 1 := by
      rw [← map_add]
      have hsum : s₁ * star s₁ + s₂ * star s₂ = 1 := cuntzAlg_range_add
      rw [hsum, hω1]
    rw [hsf]
    have h2 : (2 : ℂ) * ω (s₂ * star s₂) = 1 := by linear_combination hω_sum - hω_eq
    have hinv := congrArg ((2 : ℂ)⁻¹ * ·) h2
    simpa [← mul_assoc] using hinv
  have hF_eq : adOp (B := cuntzModel) u a = Ψ (U₀ x₀ * A₀ x₀ - A₀ x₀ * U₀ x₀) := by
    change Ψ (U₀ x₀) * Ψ (A₀ x₀) - Ψ (A₀ x₀) * Ψ (U₀ x₀) = _
    rw [map_sub, map_mul, map_mul]
  have hF_dir : (adOp (B := cuntzModel) u a : CuntzAlg) ∈ cuntzDir := by
    have hfactor : adOp (B := cuntzModel) u a = s₁ * Ψ (M x₀) * star s₂ := by
      rw [hF_eq, hF0_factor, map_mul, map_mul, map_star, hΨG1, hΨG2]
    rw [hfactor]
    exact cuntzDir_cross_mem (Ψ (M x₀))
  have hF_ne : adOp (B := cuntzModel) u a ≠ 0 := by
    rw [hF_eq]
    intro h0
    exact hF0_ne (Ψ.injective (h0.trans (map_zero Ψ).symm))
  have hF_op_ne : fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
      (leftMulCLM (B := cuntzModel) a) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : cuntzModel.Alg →L[ℂ] cuntzModel.Alg ↦ T 1) h0
    change (u * (a * 1) - (a * 1) * u) - a * (u * 1 - 1 * u) = 0 at h1
    simp only [mul_one, one_mul, sub_self, mul_zero, sub_zero] at h1
    exact hF_ne h1
  have hkms_tr : ∀ z₀ : cuntzModel.Alg,
      IsKmsAnalytic (B := cuntzModel) ω₀ σ₀ (star z₀) →
      IsKmsAnalytic (B := cuntzModel) ω σ (star (Ψ z₀)) := by
    intro z₀ hkms0
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change ω₀ (Ψ.symm (star (Ψ z₀) * y)) = ω₀ (Ψ.symm (y * Ψ (σ₀ (Ψ.symm (star (Ψ z₀))))))
    rw [map_mul Ψ.symm, map_star Ψ.symm, Ψ.symm_apply_apply, map_mul Ψ.symm,
      Ψ.symm_apply_apply]
    exact congrArg (fun T : StrongDual ℂ cuntzModel.Alg ↦ T (Ψ.symm y)) hkms0
  have hΦσ_tr : ∀ z₀ : cuntzModel.Alg,
      Φ₀ (σ₀ (star z₀)) = σ₀ (star (Φ₀ z₀)) →
      Φ (σ (star (Ψ z₀))) = σ (star (Φ (Ψ z₀))) := by
    intro z₀ hΦ0σ0
    change Φ (Ψ (σ₀ (Ψ.symm (star (Ψ z₀))))) = Ψ (σ₀ (Ψ.symm (star (Φ (Ψ z₀)))))
    rw [map_star Ψ.symm, Ψ.symm_apply_apply, map_star Ψ.symm, ← hΦ0_conj z₀, ← hΦ0σ0,
      ← hΦ_eq (Ψ (σ₀ _)), Ψ.symm_apply_apply]
  have hkms_s1 : IsKmsAnalytic (B := cuntzModel) ω σ (star s₁) := by
    rw [← hΨG1]; exact hkms_tr (G₁ x₀) hkms0_1
  have hkms_s2 : IsKmsAnalytic (B := cuntzModel) ω σ (star s₂) := by
    rw [← hΨG2]; exact hkms_tr (G₂ x₀) hkms0_2
  have hσ_s1 : ω (s₁ * star s₁) • σ (star s₁) = star s₁ := by
    change ω₀ (Ψ.symm (s₁ * star s₁)) • Ψ (σ₀ (Ψ.symm (star s₁))) = star s₁
    rw [map_mul Ψ.symm, map_star Ψ.symm, hΨs1, ← map_smul Ψ, hσ0_s1,
      map_star Ψ, hΨG1]
  have hσ_s2 : ω (s₂ * star s₂) • σ (star s₂) = star s₂ := by
    change ω₀ (Ψ.symm (s₂ * star s₂)) • Ψ (σ₀ (Ψ.symm (star s₂))) = star s₂
    rw [map_mul Ψ.symm, map_star Ψ.symm, hΨs2, ← map_smul Ψ, hσ0_s2,
      map_star Ψ, hΨG2]
  have hkms_u : IsKmsAnalytic (B := cuntzModel) ω σ (star u) := hkms_tr (U₀ x₀) hkms0_u
  have hkms_a : IsKmsAnalytic (B := cuntzModel) ω σ (star a) := hkms_tr (A₀ x₀) hkms0_a
  have hΦσ_u : Φ (σ (star u)) = σ (star (Φ u)) := hΦσ_tr (U₀ x₀) hΦ0σ0_u
  have hΦσ_a : Φ (σ (star a)) = σ (star (Φ a)) := hΦσ_tr (A₀ x₀) hΦ0σ0_a
  have hadj_u : IsKreinAdjoint (B := cuntzModel) ω Φ
      (adOp (B := cuntzModel) u) (kmsAdOp (B := cuntzModel) σ (Φ u)) :=
    isKreinAdjoint_adOp_kms (B := cuntzModel) ω Φ σ u hΦsymm hkms_u hΦσ_u
  have hadj_a : IsKreinAdjoint (B := cuntzModel) ω Φ
      (adOp (B := cuntzModel) a) (kmsAdOp (B := cuntzModel) σ (Φ a)) :=
    isKreinAdjoint_adOp_kms (B := cuntzModel) ω Φ σ a hΦsymm hkms_a hΦσ_a
  have hkrein_tr : ∀ z₀ : cuntzModel.Alg,
      star (Φ₀ z₀) * (U₀ x₀ * A₀ x₀ - A₀ x₀ * U₀ x₀) -
        (U₀ x₀ * A₀ x₀ - A₀ x₀ * U₀ x₀) * σ₀ (star (Φ₀ z₀)) = 0 →
      kmsAdOp (B := cuntzModel) σ (Φ (Ψ z₀)) (adOp (B := cuntzModel) u a) = 0 := by
    intro z₀ h0
    change star (Φ (Ψ z₀)) * adOp (B := cuntzModel) u a -
      adOp (B := cuntzModel) u a * σ (star (Φ (Ψ z₀))) = 0
    have hΦz : Φ (Ψ z₀) = Ψ (Φ₀ z₀) := by
      have h := hΦ_eq (Ψ z₀); rw [Ψ.symm_apply_apply] at h; exact h.symm
    rw [hF_eq, hΦz]
    change star (Ψ (Φ₀ z₀)) * Ψ (U₀ x₀ * A₀ x₀ - A₀ x₀ * U₀ x₀) -
      Ψ (U₀ x₀ * A₀ x₀ - A₀ x₀ * U₀ x₀) * Ψ (σ₀ (Ψ.symm (star (Ψ (Φ₀ z₀))))) = 0
    rw [← map_star Ψ, Ψ.symm_apply_apply, ← map_mul Ψ, ← map_mul Ψ, ← map_sub Ψ, h0, map_zero]
  have hkrein_u : kmsAdOp (B := cuntzModel) σ (Φ u) (adOp (B := cuntzModel) u a) = 0 :=
    hkrein_tr (U₀ x₀) hkrein0_u
  have hkrein_a : kmsAdOp (B := cuntzModel) σ (Φ a) (adOp (B := cuntzModel) u a) = 0 :=
    hkrein_tr (A₀ x₀) hkrein0_a
  have hω_eval : ∀ z : cuntzModel.Alg,
      ω (star z) = star (ω z) ∧ ((0 : cuntzModel.Alg) ≤ z → ω z = 0 → z = 0) := by
    intro z
    let K₀ : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
      (leftMulCLM (B := cuntzModel) (Ψ.symm z)).comp
        ((leftMulCLM (B := cuntzModel) (star (G₁ x₀))).comp G₁)
    have hK0 : K₀ x₀ = Ψ.symm z := by
      change Ψ.symm z * (star (G₁ x₀) * G₁ x₀) = Ψ.symm z; rw [hG1, mul_one]
    rcases hω0_all K₀ with ⟨hstar, hpos⟩
    refine ⟨?_, ?_⟩
    · change ω₀ (Ψ.symm (star z)) = star (ω₀ (Ψ.symm z))
      rw [map_star, ← hK0]; exact hstar
    · intro hnn h0
      have hnn0 : (0 : cuntzModel.Alg) ≤ K₀ x₀ := by
        rw [hK0]; exact map_nonneg Ψ.symm.toStarAlgHom hnn
      have h0' : K₀ x₀ = 0 := (hpos hnn0).2 (by rw [hK0]; exact h0)
      rw [hK0] at h0'
      exact Ψ.symm.injective (h0'.trans (map_zero Ψ.symm).symm)
  let S₁ : cuntzModel.Alg →L[ℂ] cuntzModel.Alg := ContinuousLinearMap.id ℂ cuntzModel.Alg
  let S₂ : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
    (leftMulCLM (B := cuntzModel) s₂).comp (leftMulCLM (B := cuntzModel) (star s₁))
  let U : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
    (leftMulCLM (B := cuntzModel) u).comp (leftMulCLM (B := cuntzModel) (star s₁))
  let A : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
    (leftMulCLM (B := cuntzModel) a).comp (leftMulCLM (B := cuntzModel) (star s₁))
  have hS1s : S₁ s₁ = s₁ := rfl
  have hS2s : S₂ s₁ = s₂ := by
    change s₂ * (star s₁ * s₁) = s₂
    have h1 : star s₁ * s₁ = 1 := cuntzS1Alg_star_mul
    rw [h1, mul_one]
  have hUs : U s₁ = u := by
    change u * (star s₁ * s₁) = u
    have h1 : star s₁ * s₁ = 1 := cuntzS1Alg_star_mul
    rw [h1, mul_one]
  have hAs : A s₁ = a := by
    change a * (star s₁ * s₁) = a
    have h1 : star s₁ * s₁ = 1 := cuntzS1Alg_star_mul
    rw [h1, mul_one]
  have hstat_clm := (ym_cuntzFrame_krein_coupled_euler_lagrange (B := cuntzModel) ω Φ σ S₁ S₂ U A
    s₁ cuntzS1Alg_star_mul (by rw [hS1s, hS2s]; exact cuntzAlg_range_add) hΦsymm hωΦ
    cuntzSignAut_apply_s1 (by rw [hS2s]; exact cuntzSignAut_apply_s2)
    (by rw [hS1s, hS2s]; exact hω_eq) hω_pos hkms_s1 (by rw [hS2s]; exact hkms_s2)
    hσ_s1 (by rw [hS2s]; exact hσ_s2) (by rw [hUs]; exact hkms_u) (by rw [hUs]; exact hΦσ_u)
    (by rw [hAs]; exact hkms_a) (by rw [hAs]; exact hΦσ_a)
    (fun T ↦ hω_eval (T s₁))).mpr ⟨by rw [hUs, hAs]; exact hkrein_u,
      by rw [hUs, hAs]; exact hkrein_a⟩
  have hstat : ∀ k h : cuntzModel.Alg,
      (ω (star (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
            (leftMulCLM (B := cuntzModel) a) s₁) *
          Φ ((fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) k)
                (leftMulCLM (B := cuntzModel) a) +
              fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
                (leftMulCLM (B := cuntzModel) h)) s₁)) +
        ω (star (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
            (leftMulCLM (B := cuntzModel) a) s₂) *
          Φ ((fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) k)
                (leftMulCLM (B := cuntzModel) a) +
              fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
                (leftMulCLM (B := cuntzModel) h)) s₂))) +
      (ω (star ((fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) k)
                (leftMulCLM (B := cuntzModel) a) +
              fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
                (leftMulCLM (B := cuntzModel) h)) s₁) *
          Φ (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
            (leftMulCLM (B := cuntzModel) a) s₁)) +
        ω (star ((fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) k)
                (leftMulCLM (B := cuntzModel) a) +
              fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
                (leftMulCLM (B := cuntzModel) h)) s₂) *
          Φ (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
            (leftMulCLM (B := cuntzModel) a) s₂))) = 0 := by
    intro k h
    let K : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
      (leftMulCLM (B := cuntzModel) k).comp (leftMulCLM (B := cuntzModel) (star s₁))
    let H : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
      (leftMulCLM (B := cuntzModel) h).comp (leftMulCLM (B := cuntzModel) (star s₁))
    have hKs : K s₁ = k := by
      change k * (star s₁ * s₁) = k
      have h1 : star s₁ * s₁ = 1 := cuntzS1Alg_star_mul
      rw [h1, mul_one]
    have hHs : H s₁ = h := by
      change h * (star s₁ * s₁) = h
      have h1 : star s₁ * s₁ = 1 := cuntzS1Alg_star_mul
      rw [h1, mul_one]
    simpa only [hS1s, hS2s, hUs, hAs, hKs, hHs] using hstat_clm K H
  have hnull := ym_cuntzFrame_krein_stationary_implies_null (B := cuntzModel) ω Φ σ S₁ S₂ U A s₁
    (by rw [hS1s, hS2s]; exact cuntzAlg_range_add) hΦsymm cuntzSignAut_apply_s1
    (by rw [hS2s]; exact cuntzSignAut_apply_s2) (by rw [hS1s, hS2s]; exact hω_eq)
    (ne_of_gt hω_pos) hkms_s1 (by rw [hS2s]; exact hkms_s2) hσ_s1 (by rw [hS2s]; exact hσ_s2)
    (by rw [hUs]; exact hkms_u) (by rw [hUs]; exact hΦσ_u) (by rw [hUs, hAs]; exact hkrein_u)
  simp only [hS1s, hS2s, hUs, hAs] at hnull
  have heucl_u : kmsAdOp (B := cuntzModel) σ u (adOp (B := cuntzModel) u a) ≠ 0 := fun h0 ↦
    hF_op_ne ((ym_cuntzFrame_eucl_stationary_iff_flat (B := cuntzModel) ω σ S₁ U A s₁
      cuntzS1Alg_star_mul (by rw [hUs]; exact hkms_u)
      (fun T ↦ (hω_eval (T s₁)).2)).mp (by rw [hUs, hAs]; exact h0) |> fun h ↦ by
        rwa [hUs, hAs] at h)
  have heucl_a : kmsAdOp (B := cuntzModel) σ a (adOp (B := cuntzModel) u a) ≠ 0 := by
    intro h0
    have h0' : kmsAdOp (B := cuntzModel) σ (A s₁) (adOp (B := cuntzModel) (A s₁) (U s₁)) = 0 := by
      rw [hUs, hAs]
      have hneg : adOp (B := cuntzModel) a u = -(adOp (B := cuntzModel) u a) := by
        change a * u - u * a = -(u * a - a * u); abel
      rw [hneg, map_neg, h0, neg_zero]
    have hflat := (ym_cuntzFrame_eucl_stationary_iff_flat (B := cuntzModel) ω σ S₁ A U s₁
      cuntzS1Alg_star_mul (by rw [hAs]; exact hkms_a)
      (fun T ↦ (hω_eval (T s₁)).2)).mp h0'
    have h1 := congrArg (fun T : cuntzModel.Alg →L[ℂ] cuntzModel.Alg ↦ T 1) hflat
    rw [hUs, hAs] at h1
    change (a * (u * 1) - (u * 1) * a) - u * (a * 1 - 1 * a) = 0 at h1
    simp only [mul_one, one_mul, sub_self, mul_zero, sub_zero] at h1
    exact hF_ne (by change u * a - a * u = 0; rw [← neg_eq_zero]; simpa [neg_sub] using h1)
  have hα_eq : ∀ y : cuntzModel.Alg, Ψ (α₀ (Ψ.symm y)) = αs y := fun y ↦ by
    let K₀ : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
      (leftMulCLM (B := cuntzModel) (Ψ.symm y)).comp
        ((leftMulCLM (B := cuntzModel) (star (G₁ x₀))).comp G₁)
    have hK0 : K₀ x₀ = Ψ.symm y := by
      change Ψ.symm y * (star (G₁ x₀) * G₁ x₀) = Ψ.symm y; rw [hG1, mul_one]
    have h0 := hα0_eq K₀
    rw [hK0] at h0
    rw [h0, map_add Ψ, map_mul Ψ, map_mul Ψ, map_mul Ψ, map_mul Ψ, map_star Ψ, map_star Ψ, hΨG1,
      hΨG2, Ψ.apply_symm_apply]
    rfl
  have hω_shift : ω.comp (starAlgHomCLM (B := cuntzModel) αs) = ω := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change ω₀ (Ψ.symm (αs y)) = ω₀ (Ψ.symm y)
    rw [← hα_eq y, Ψ.symm_apply_apply]
    exact congrArg (fun T : StrongDual ℂ cuntzModel.Alg ↦ T (Ψ.symm y)) hω0_α0
  have hrg_ne : rgBeta (B := cuntzModel) αs
      (fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
        (leftMulCLM (B := cuntzModel) a)) ≠ 0 := by
    rw [← hUs, ← hAs, fieldStrength_adOp_leftMulCLM (B := cuntzModel) U A s₁, hUs, hAs]
    intro h0
    have hfix := (rgBeta_leftMulCLM_eq_zero_iff (B := cuntzModel) αs
      (adOp (B := cuntzModel) u a)).mp h0
    rw [hF_eq, ← hα_eq, Ψ.symm_apply_apply] at hfix
    exact hα0F_ne (Ψ.injective hfix)
  have hinv_L_eq : invMetricOp (B := cuntzModel) L (adOp (B := cuntzModel) u a) =
      star (Φ (adOp (B := cuntzModel) u a) - adOp (B := cuntzModel) u a) *
        (Φ (adOp (B := cuntzModel) u a) - adOp (B := cuntzModel) u a) :=
    invMetricOp_aut_sub_one (B := cuntzModel) Φ (adOp (B := cuntzModel) u a)
  have hinv_L_nn : (0 : cuntzModel.Alg) ≤ invMetricOp (B := cuntzModel) L
      (adOp (B := cuntzModel) u a) := by
    rw [hinv_L_eq]; exact star_mul_self_nonneg _
  have hinv_L_ne : invMetricOp (B := cuntzModel) L (adOp (B := cuntzModel) u a) ≠ 0 := by
    rw [hinv_L_eq]
    intro hsq0
    have hΦF : Φ (adOp (B := cuntzModel) u a) = adOp (B := cuntzModel) u a :=
      sub_eq_zero.mp (star_mul_self_eq_zero.mp hsq0)
    have hωFF : ω (star (adOp (B := cuntzModel) u a) * adOp (B := cuntzModel) u a) = 0 := by
      let FA : cuntzModel.Alg →L[ℂ] cuntzModel.Alg := (adOp (B := cuntzModel) u).comp A
      have hcol := cuntzFrame_kreinPair_leftMulCLM (B := cuntzModel) ω Φ σ S₁ S₂ FA FA s₁
        (by rw [hS1s, hS2s]; exact cuntzAlg_range_add) cuntzSignAut_apply_s1
        (by rw [hS2s]; exact cuntzSignAut_apply_s2) (by rw [hS1s, hS2s]; exact hω_eq)
        hkms_s1 (by rw [hS2s]; exact hkms_s2) hσ_s1 (by rw [hS2s]; exact hσ_s2)
      have hFA : FA s₁ = adOp (B := cuntzModel) u a := by
        change adOp (B := cuntzModel) u (A s₁) = _; rw [hAs]
      have hF_op : fieldStrength (B := cuntzModel) (adOp (B := cuntzModel) u)
          (leftMulCLM (B := cuntzModel) a) =
          leftMulCLM (B := cuntzModel) (adOp (B := cuntzModel) u a) := by
        simpa only [hUs, hAs] using fieldStrength_adOp_leftMulCLM (B := cuntzModel) U A s₁
      rw [hFA, ← hF_op, hS1s, hS2s, hnull, mul_zero] at hcol
      rw [hΦF] at hcol
      exact neg_eq_zero.mp hcol.symm
    exact hF_ne (star_mul_self_eq_zero.mp ((hω_eval _).2 (star_mul_self_nonneg _) hωFF))
  have hω_inv_L_ne : ω (invMetricOp (B := cuntzModel) L (adOp (B := cuntzModel) u a)) ≠ 0 :=
    fun h0 ↦ hinv_L_ne ((hω_eval _).2 hinv_L_nn h0)
  exact ⟨ω, σ, u, a, f, hω1, hω_shift, hωΦ, hσ1, hf_dir, hf_val, hF_dir, hF_op_ne, hadj_u, hadj_a,
    hkrein_u, hkrein_a, hstat, hnull, heucl_u, heucl_a, hrg_ne, hinv_L_nn, hω_inv_L_ne⟩

/-- Every `BoundedSystem` is `*-algebra`-isomorphic to `cuntzModel`. -/
theorem iso_cuntzModel (B : BoundedSystem.{u}) :
    Nonempty (B.Alg ≃⋆ₐ[ℂ] CuntzAlg) := by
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
  exact ⟨Φ⟩

end BoundedSystem
