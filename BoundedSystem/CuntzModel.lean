module

public import BoundedSystem.System
public import BoundedSystem.Propagator
public import BoundedSystem.RGFlow
public import BoundedSystem.UnifiedFieldTheory
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
This module constructs a C⋆-algebraic witness by realizing the Cuntz algebra `O₂ = C*(S₁, S₂)` on
`ℓ²(CuntzIdx)`:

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

/-- Any closed `*-subalgebra` of `CuntzAlg` containing `cuntzS1Alg` and `cuntzS2Alg` is all of
`CuntzAlg`. -/
theorem cuntzAlg_gen_closed (S : StarSubalgebra ℂ CuntzAlg) (hS : IsClosed (S : Set CuntzAlg))
    (hs1 : cuntzS1Alg ∈ S) (hs2 : cuntzS2Alg ∈ S) (x : CuntzAlg) : x ∈ S := by
  have hadj : StarAlgebra.adjoin ℂ ({cuntzS1Alg, cuntzS2Alg} : Set CuntzAlg) ≤ S := by
    rw [StarAlgebra.adjoin_le_iff]; rintro y (rfl | rfl) <;> assumption
  have hcl := StarSubalgebra.topologicalClosure_minimal hadj hS
  rw [cuntzAlg_topClosure_adjoin] at hcl
  exact hcl trivial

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

/-- `cuntzDir` intersects the positive cone of `CuntzAlg` trivially (`cuntzDir ∩ A₊ = {0}`). -/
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
  have hgenC' := cuntzAlg_gen_closed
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

/-- The canonical non-surjective shift `*-endomorphism` `x ↦ s₁ x s₁* + s₂ x s₂*` on `CuntzAlg`. -/
noncomputable def cuntzShift : CuntzAlg →⋆ₐ[ℂ] CuntzAlg where
  toFun x := cuntzS1Alg * x * star cuntzS1Alg + cuntzS2Alg * x * star cuntzS2Alg
  map_one' := by rw [mul_one, mul_one]; exact cuntzAlg_range_add
  map_mul' x y := by
    have h12 : star cuntzS1Alg * cuntzS2Alg = 0 := cuntzS1Alg_star_mul_S2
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
        _ = 0 := by rw [cuntzS1Alg_star_mul_S2, mul_zero]
    have hb : star cuntzS1Alg * (cuntzS2Alg * x * star cuntzS2Alg * cuntzS2Alg) = 0 := by
      calc star cuntzS1Alg * (cuntzS2Alg * x * star cuntzS2Alg * cuntzS2Alg)
          = (star cuntzS1Alg * cuntzS2Alg) * (x * star cuntzS2Alg * cuntzS2Alg) := by
              simp only [mul_assoc]
        _ = 0 := by rw [cuntzS1Alg_star_mul_S2, zero_mul]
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
          _ = 0 := by rw [cuntzS1Alg_star_mul_S2, mul_zero]
      have hb : star cuntzS1Alg *
          (cuntzS2Alg * (cuntzS1Alg * star cuntzS2Alg) * star cuntzS2Alg * cuntzS2Alg) = 0 := by
        calc star cuntzS1Alg *
            (cuntzS2Alg * (cuntzS1Alg * star cuntzS2Alg) * star cuntzS2Alg * cuntzS2Alg)
            = (star cuntzS1Alg * cuntzS2Alg) *
                ((cuntzS1Alg * star cuntzS2Alg) * star cuntzS2Alg * cuntzS2Alg) := by
                simp only [mul_assoc]
          _ = 0 := by rw [cuntzS1Alg_star_mul_S2, zero_mul]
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

/-- The weighted Cuntz transfer operator
`b ↦ p₁ • (star (Φ s₁) * b * Φ s₁) + p₂ • (star (Φ s₂) * b * Φ s₂)` on `CuntzAlg`. -/
noncomputable def cuntzTransfer (Φ : CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg) (p₁ p₂ : ℝ) :
    CuntzAlg →L[ℂ] CuntzAlg :=
  (p₁ : ℂ) • ((leftMulCLM (B := cuntzModel) (star (Φ cuntzS1Alg))).comp
      (rightMulCLM (B := cuntzModel) (Φ cuntzS1Alg))) +
    (p₂ : ℂ) • ((leftMulCLM (B := cuntzModel) (star (Φ cuntzS2Alg))).comp
      (rightMulCLM (B := cuntzModel) (Φ cuntzS2Alg)))

/-- For `Φ = cuntzSignAut`, the signs cancel and `cuntzTransfer` reduces to
`b ↦ p₁ • (star s₁ * b * s₁) + p₂ • (star s₂ * b * s₂)`. -/
theorem cuntzTransfer_signAut (p₁ p₂ : ℝ) (b : CuntzAlg) :
    cuntzTransfer cuntzSignAut p₁ p₂ b =
      (p₁ : ℂ) • (star cuntzS1Alg * b * cuntzS1Alg) +
        (p₂ : ℂ) • (star cuntzS2Alg * b * cuntzS2Alg) := by
  change (p₁ : ℂ) • (star (cuntzSignAut cuntzS1Alg) * (b * cuntzSignAut cuntzS1Alg)) +
      (p₂ : ℂ) • (star (cuntzSignAut cuntzS2Alg) * (b * cuntzSignAut cuntzS2Alg)) = _
  simp [cuntzSignAut_apply_s1, cuntzSignAut_apply_s2, mul_assoc]

/-- Any functional `ω` satisfying the weighted KMS relations `ω (sᵢ * y) = pᵢ * ω (y * sᵢ)` makes
`cuntzTransfer Φ p₁ p₂` the exact Krein adjoint of the non-surjective shift `cuntzShift` for every
involutive `Φ`. -/
theorem isKreinAdjoint_cuntzShift (ω : StrongDual ℂ CuntzAlg) (Φ : CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg)
    (p₁ p₂ : ℝ) (hΦinv : Φ.symm = Φ)
    (hkms1 : ∀ y : CuntzAlg, ω (cuntzS1Alg * y) = (p₁ : ℂ) * ω (y * cuntzS1Alg))
    (hkms2 : ∀ y : CuntzAlg, ω (cuntzS2Alg * y) = (p₂ : ℂ) * ω (y * cuntzS2Alg)) :
    IsKreinAdjoint (B := cuntzModel) ω Φ
      (starAlgHomCLM (B := cuntzModel) cuntzShift) (cuntzTransfer Φ p₁ p₂) := by
  have hΦ2 : ∀ y : CuntzAlg, Φ (Φ y) = y := fun y ↦ by simpa [hΦinv] using Φ.apply_symm_apply y
  intro (a : CuntzAlg)
  apply ContinuousLinearMap.ext
  intro (b : CuntzAlg)
  change ω (star (cuntzS1Alg * a * star cuntzS1Alg + cuntzS2Alg * a * star cuntzS2Alg) * Φ b) =
    ω (star a * Φ ((p₁ : ℂ) • (star (Φ cuntzS1Alg) * (b * Φ cuntzS1Alg)) +
      (p₂ : ℂ) • (star (Φ cuntzS2Alg) * (b * Φ cuntzS2Alg))))
  have hL : star (cuntzS1Alg * a * star cuntzS1Alg + cuntzS2Alg * a * star cuntzS2Alg) * Φ b =
      cuntzS1Alg * (star a * star cuntzS1Alg * Φ b) +
        cuntzS2Alg * (star a * star cuntzS2Alg * Φ b) := by
    rw [star_add, star_mul, star_mul, star_star, star_mul, star_mul, star_star, add_mul]
    simp only [mul_assoc]
  have hR1 : Φ (star (Φ cuntzS1Alg) * (b * Φ cuntzS1Alg)) = star cuntzS1Alg * Φ b * cuntzS1Alg := by
    rw [map_mul, map_mul, map_star, hΦ2, mul_assoc]
  have hR2 : Φ (star (Φ cuntzS2Alg) * (b * Φ cuntzS2Alg)) = star cuntzS2Alg * Φ b * cuntzS2Alg := by
    rw [map_mul, map_mul, map_star, hΦ2, mul_assoc]
  rw [hL, map_add, hkms1, hkms2, map_add, map_smul, map_smul, hR1, hR2, mul_add, mul_smul_comm,
    mul_smul_comm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [mul_assoc]

/-- Applying the map entrywise to any `n × n` Gram-positive matrix `star X * X` yields a finite sum
of `n × n` Gram-positive matrices `∑ k, star (X.map (· * K k)) * (X.map (· * K k))`. -/
theorem finiteKraus_matrix_gram (m : ℕ) (K : Fin m → CuntzAlg) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) CuntzAlg) :
    (star X * X).map (fun y ↦ ∑ k : Fin m, star (K k) * y * K k) =
      ∑ k : Fin m, star (X.map (· * K k)) * (X.map (· * K k)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.sum_apply,
    Finset.mul_sum, Finset.sum_mul, star_mul, mul_assoc]

/-- Positivity of the `n × n` matrix amplification of any finite-Kraus map on every Gram-positive
matrix `star X * X` in `Matrix (Fin n) (Fin n) CuntzAlg`, evaluated on any vector `v`. -/
theorem finiteKraus_matrix_gram_nonneg (m : ℕ) (K : Fin m → CuntzAlg) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) CuntzAlg) (v : Fin n → CuntzAlg) :
    (0 : CuntzAlg) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        star (v i) *
          ((star X * X).map (fun y ↦ ∑ k : Fin m, star (K k) * y * K k) i j) * v j := by
  rw [finiteKraus_matrix_gram]
  let z : Fin m → Fin n → CuntzAlg := fun k r ↦ ∑ j : Fin n, X r j * K k * v j
  have htot : ∑ k : Fin m, ∑ r : Fin n, star (z k r) * z k r =
      ∑ i : Fin n, ∑ j : Fin n,
        star (v i) *
          ((∑ k : Fin m, star (X.map (· * K k)) * (X.map (· * K k))) i j) * v j := by
    have hkr : ∀ (k : Fin m) (r : Fin n), star (z k r) * z k r =
        ∑ i : Fin n, ∑ j : Fin n,
          star (v i) * (star (X r i * K k) * (X r j * K k)) * v j := fun k r ↦ by
      dsimp only [z]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul]
      simp only [mul_assoc]
    simp_rw [hkr]
    rw [Finset.sum_comm]
    have hswap : ∀ r : Fin n,
        (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          star (v i) * (star (X r i * K k) * (X r j * K k)) * v j) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m,
          star (v i) * (star (X r i * K k) * (X r j * K k)) * v j := fun r ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply,
      Finset.mul_sum, Finset.sum_mul]
  rw [← htot]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦ star_mul_self_nonneg (z k r)

/-- Arbitrary-order complete positivity (algebraic Choi criterion at every order `n : ℕ`) for any
finite-Kraus map `y ↦ ∑ k, star (K k) * y * K k` of arbitrary Kraus rank `m : ℕ` on `CuntzAlg`. -/
theorem finiteKraus_completely_positive (m : ℕ) (K : Fin m → CuntzAlg)
    (n : ℕ) (a b : Fin n → CuntzAlg) :
    (0 : CuntzAlg) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        star (b i) * (∑ k : Fin m, star (K k) * (star (a i) * a j) * K k) * b j := by
  let z : Fin m → CuntzAlg := fun k ↦ ∑ i : Fin n, a i * K k * b i
  have htot : ∑ k : Fin m, star (z k) * z k =
      ∑ i : Fin n, ∑ j : Fin n,
        star (b i) * (∑ k : Fin m, star (K k) * (star (a i) * a j) * K k) * b j := by
    have hk : ∀ k : Fin m, star (z k) * z k =
        ∑ i : Fin n, ∑ j : Fin n,
          star (b i) * (star (K k) * (star (a i) * a j) * K k) * b j := fun k ↦ by
      dsimp only [z]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul, star_mul]
      simp only [mul_assoc]
    simp_rw [hk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← htot]
  exact Finset.sum_nonneg fun k _ ↦ star_mul_self_nonneg (z k)

private theorem stinespring_conj {B : BoundedSystem.{u}} (K : B.Alg) :
    ∃ (K' : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      (leftMulCLM (B := B) (star K)).comp (rightMulCLM (B := B) K) =
        stinespringOp (B := B) K' α :=
  ⟨K, StarAlgHom.id ℂ B.Alg, by ext x; rfl⟩

private theorem stinespring_conj_right {B : BoundedSystem.{u}} (K : B.Alg) :
    ∃ (K' : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      (leftMulCLM (B := B) K).comp (rightMulCLM (B := B) (star K)) =
        stinespringOp (B := B) K' α := by
  refine ⟨star K, StarAlgHom.id ℂ B.Alg, ?_⟩
  ext x
  change K * (x * star K) = star (star K) * (x * star K)
  rw [star_star]

private theorem stinespring_smul {B : BoundedSystem.{u}} (c : ℝ) (hc : 0 ≤ c)
    (T : B.Alg →L[ℂ] B.Alg)
    (hT : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg), T = stinespringOp (B := B) K α) :
    ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      (c : ℂ) • T = stinespringOp (B := B) K α := by
  rcases hT with ⟨K, α, rfl⟩
  refine ⟨((Real.sqrt c : ℝ) : ℂ) • K, α, ?_⟩
  ext x
  change (c : ℂ) • (star K * (α x * K)) =
    star (((Real.sqrt c : ℝ) : ℂ) • K) * (α x * (((Real.sqrt c : ℝ) : ℂ) • K))
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, smul_smul]
  congr 1
  exact_mod_cast (Real.mul_self_sqrt hc).symm

private theorem stinespring_comp {B : BoundedSystem.{u}} (T₁ T₂ : B.Alg →L[ℂ] B.Alg)
    (h₁ : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg), T₁ = stinespringOp (B := B) K α)
    (h₂ : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg), T₂ = stinespringOp (B := B) K α) :
    ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      T₁.comp T₂ = stinespringOp (B := B) K α := by
  rcases h₁ with ⟨K₁, α₁, rfl⟩
  rcases h₂ with ⟨K₂, α₂, rfl⟩
  refine ⟨α₁ K₂ * K₁, α₁.comp α₂, ?_⟩
  ext x
  change star K₁ * (α₁ (star K₂ * (α₂ x * K₂)) * K₁) =
    star (α₁ K₂ * K₁) * (α₁ (α₂ x) * (α₁ K₂ * K₁))
  simp only [map_mul, map_star, star_mul, mul_assoc]

private theorem stinespring_add {B : BoundedSystem.{u}} (T₁ T₂ : B.Alg →L[ℂ] B.Alg)
    (h₁ : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg), T₁ = stinespringOp (B := B) K α)
    (h₂ : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg), T₂ = stinespringOp (B := B) K α) :
    ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      T₁ + T₂ = stinespringOp (B := B) K α := by
  rcases h₁ with ⟨K₁, α₁, rfl⟩
  rcases h₂ with ⟨K₂, α₂, rfl⟩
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
    exact star_mul_self_eq_zero.mp hsq
  have h21 : star s₂ * s₁ = 0 := by
    have h := congrArg star h12
    simpa only [star_mul, star_star, star_zero] using h
  let α : B.Alg →⋆ₐ[ℂ] B.Alg :=
    { toFun := fun x ↦ s₁ * α₁ x * star s₁ + s₂ * α₂ x * star s₂
      map_one' := by rw [map_one, map_one, mul_one, mul_one]; exact hsum
      map_mul' := fun x y ↦ by
        rw [map_mul, map_mul]
        have hc1 : (s₁ * α₁ x * star s₁) * (s₂ * α₂ y * star s₂) = 0 := by
          calc (s₁ * α₁ x * star s₁) * (s₂ * α₂ y * star s₂)
              = s₁ * α₁ x * (star s₁ * s₂) * α₂ y * star s₂ := by simp only [mul_assoc]
            _ = 0 := by rw [h12, mul_zero, zero_mul, zero_mul]
        have hc2 : (s₂ * α₂ x * star s₂) * (s₁ * α₁ y * star s₁) = 0 := by
          calc (s₂ * α₂ x * star s₂) * (s₁ * α₁ y * star s₁)
              = s₂ * α₂ x * (star s₂ * s₁) * α₁ y * star s₁ := by simp only [mul_assoc]
            _ = 0 := by rw [h21, mul_zero, zero_mul, zero_mul]
        have hd1 : (s₁ * α₁ x * star s₁) * (s₁ * α₁ y * star s₁) =
            s₁ * (α₁ x * α₁ y) * star s₁ := by
          calc (s₁ * α₁ x * star s₁) * (s₁ * α₁ y * star s₁)
              = s₁ * α₁ x * (star s₁ * s₁) * α₁ y * star s₁ := by simp only [mul_assoc]
            _ = s₁ * (α₁ x * α₁ y) * star s₁ := by rw [h1, mul_one]; simp only [mul_assoc]
        have hd2 : (s₂ * α₂ x * star s₂) * (s₂ * α₂ y * star s₂) =
            s₂ * (α₂ x * α₂ y) * star s₂ := by
          calc (s₂ * α₂ x * star s₂) * (s₂ * α₂ y * star s₂)
              = s₂ * α₂ x * (star s₂ * s₂) * α₂ y * star s₂ := by simp only [mul_assoc]
            _ = s₂ * (α₂ x * α₂ y) * star s₂ := by rw [h2, mul_one]; simp only [mul_assoc]
        rw [add_mul, mul_add, mul_add, hc1, hc2, hd1, hd2, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add, map_add]; simp only [mul_add, add_mul]; abel
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_one, mul_smul_comm,
          smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_one, mul_one, hsum]
      map_star' := fun x ↦ by
        simp only [map_star, star_add, star_mul, star_star, mul_assoc] }
  refine ⟨s₁ * K₁ + s₂ * K₂, α, ?_⟩
  ext x
  change star K₁ * (α₁ x * K₁) + star K₂ * (α₂ x * K₂) =
    star (s₁ * K₁ + s₂ * K₂) * ((s₁ * α₁ x * star s₁ + s₂ * α₂ x * star s₂) * (s₁ * K₁ + s₂ * K₂))
  rw [star_add, star_mul, star_mul]
  have hmulR : (s₁ * α₁ x * star s₁ + s₂ * α₂ x * star s₂) * (s₁ * K₁ + s₂ * K₂) =
      s₁ * (α₁ x * K₁) + s₂ * (α₂ x * K₂) := by
    rw [add_mul, mul_add, mul_add]
    have t11 : (s₁ * α₁ x * star s₁) * (s₁ * K₁) = s₁ * (α₁ x * K₁) := by
      calc (s₁ * α₁ x * star s₁) * (s₁ * K₁) = s₁ * α₁ x * (star s₁ * s₁) * K₁ := by
            simp only [mul_assoc]
        _ = s₁ * (α₁ x * K₁) := by rw [h1, mul_one]; simp only [mul_assoc]
    have t12 : (s₁ * α₁ x * star s₁) * (s₂ * K₂) = 0 := by
      calc (s₁ * α₁ x * star s₁) * (s₂ * K₂) = s₁ * α₁ x * (star s₁ * s₂) * K₂ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h12, mul_zero, zero_mul]
    have t21 : (s₂ * α₂ x * star s₂) * (s₁ * K₁) = 0 := by
      calc (s₂ * α₂ x * star s₂) * (s₁ * K₁) = s₂ * α₂ x * (star s₂ * s₁) * K₁ := by
            simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    have t22 : (s₂ * α₂ x * star s₂) * (s₂ * K₂) = s₂ * (α₂ x * K₂) := by
      calc (s₂ * α₂ x * star s₂) * (s₂ * K₂) = s₂ * α₂ x * (star s₂ * s₂) * K₂ := by
            simp only [mul_assoc]
        _ = s₂ * (α₂ x * K₂) := by rw [h2, mul_one]; simp only [mul_assoc]
    rw [t11, t12, t21, t22, add_zero, zero_add]
  rw [hmulR, add_mul, mul_add, mul_add]
  have l11 : (star K₁ * star s₁) * (s₁ * (α₁ x * K₁)) = star K₁ * (α₁ x * K₁) := by
    calc (star K₁ * star s₁) * (s₁ * (α₁ x * K₁)) = star K₁ * (star s₁ * s₁) * (α₁ x * K₁) := by
          simp only [mul_assoc]
      _ = star K₁ * (α₁ x * K₁) := by rw [h1, mul_one]
  have l12 : (star K₁ * star s₁) * (s₂ * (α₂ x * K₂)) = 0 := by
    calc (star K₁ * star s₁) * (s₂ * (α₂ x * K₂)) = star K₁ * (star s₁ * s₂) * (α₂ x * K₂) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have l21 : (star K₂ * star s₂) * (s₁ * (α₁ x * K₁)) = 0 := by
    calc (star K₂ * star s₂) * (s₁ * (α₁ x * K₁)) = star K₂ * (star s₂ * s₁) * (α₁ x * K₁) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have l22 : (star K₂ * star s₂) * (s₂ * (α₂ x * K₂)) = star K₂ * (α₂ x * K₂) := by
    calc (star K₂ * star s₂) * (s₂ * (α₂ x * K₂)) = star K₂ * (star s₂ * s₂) * (α₂ x * K₂) := by
          simp only [mul_assoc]
      _ = star K₂ * (α₂ x * K₂) := by rw [h2, mul_one]
  rw [l11, l12, l21, l22, add_zero, zero_add]

/-- For positive weights `p₁ + p₂ = 1`, `cuntzTransfer Φ p₁ p₂` is unital, `*-preserving`, norm `1`,
an internal Stinespring corner (`stinespringOp`), and non-multiplicative
(`¬ IsMultiplicativeMap`). -/
theorem cuntzTransfer_quantum_channel (Φ : CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = 1) :
    cuntzTransfer Φ p₁ p₂ 1 = 1 ∧
    IsStarPreserving (B := cuntzModel) (cuntzTransfer Φ p₁ p₂) ∧
    ‖cuntzTransfer Φ p₁ p₂‖ = 1 ∧
    (∃ (K : cuntzModel.Alg) (α : cuntzModel.Alg →⋆ₐ[ℂ] cuntzModel.Alg),
      cuntzTransfer Φ p₁ p₂ = stinespringOp (B := cuntzModel) K α) ∧
    ¬ IsMultiplicativeMap (B := cuntzModel) (cuntzTransfer Φ p₁ p₂) := by
  let s₁ : CuntzAlg := Φ cuntzS1Alg
  let s₂ : CuntzAlg := Φ cuntzS2Alg
  have hs1 : star s₁ * s₁ = 1 := by
    dsimp only [s₁]; rw [← map_star, ← map_mul, cuntzS1Alg_star_mul, map_one]
  have hs2 : star s₂ * s₂ = 1 := by
    dsimp only [s₂]; rw [← map_star, ← map_mul, cuntzS2Alg_star_mul, map_one]
  have hs21 : star s₂ * s₁ = 0 := by
    dsimp only [s₁, s₂]; rw [← map_star, ← map_mul, cuntzS2Alg_star_mul_S1, map_zero]
  have hT_apply : ∀ y : CuntzAlg,
      cuntzTransfer Φ p₁ p₂ y =
        (p₁ : ℂ) • (star s₁ * y * s₁) + (p₂ : ℂ) • (star s₂ * y * s₂) := fun y ↦ by
    change (p₁ : ℂ) • (star s₁ * (y * s₁)) + (p₂ : ℂ) • (star s₂ * (y * s₂)) = _
    simp only [mul_assoc]
  have hT1 : cuntzTransfer Φ p₁ p₂ 1 = 1 := by
    rw [hT_apply, mul_one, mul_one, hs1, hs2, ← add_smul]
    have hsumC : ((p₁ : ℂ) + (p₂ : ℂ)) = 1 := by exact_mod_cast hsum
    rw [hsumC, one_smul]
  have hstar : IsStarPreserving (B := cuntzModel) (cuntzTransfer Φ p₁ p₂) := fun (y : CuntzAlg) ↦ by
    change cuntzTransfer Φ p₁ p₂ (star y) = star (cuntzTransfer Φ p₁ p₂ y)
    rw [hT_apply, hT_apply, star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, star_mul, star_mul, star_star, star_mul, star_mul, star_star]
    simp only [mul_assoc]
  have hnorm_s1 : ‖s₁‖ = 1 := by
    have hsq : ‖s₁‖ * ‖s₁‖ = 1 := by
      have hcs : ‖star s₁ * s₁‖ = ‖s₁‖ * ‖s₁‖ := CStarRing.norm_star_mul_self
      rw [hs1, norm_one] at hcs
      exact hcs.symm
    nlinarith [norm_nonneg s₁]
  have hnorm_s2 : ‖s₂‖ = 1 := by
    have hsq : ‖s₂‖ * ‖s₂‖ = 1 := by
      have hcs : ‖star s₂ * s₂‖ = ‖s₂‖ * ‖s₂‖ := CStarRing.norm_star_mul_self
      rw [hs2, norm_one] at hcs
      exact hcs.symm
    nlinarith [norm_nonneg s₂]
  have hnorm : ‖cuntzTransfer Φ p₁ p₂‖ = 1 := by
    have hle : ‖cuntzTransfer Φ p₁ p₂‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul, hT_apply]
      have h1 : ‖(p₁ : ℂ) • (star s₁ * y * s₁)‖ ≤ p₁ * ‖y‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp₁)]
        gcongr
        calc ‖star s₁ * y * s₁‖ ≤ ‖star s₁ * y‖ * ‖s₁‖ := norm_mul_le _ _
          _ ≤ (‖star s₁‖ * ‖y‖) * ‖s₁‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = ‖y‖ := by rw [norm_star, hnorm_s1, one_mul, mul_one]
      have h2 : ‖(p₂ : ℂ) • (star s₂ * y * s₂)‖ ≤ p₂ * ‖y‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp₂)]
        gcongr
        calc ‖star s₂ * y * s₂‖ ≤ ‖star s₂ * y‖ * ‖s₂‖ := norm_mul_le _ _
          _ ≤ (‖star s₂‖ * ‖y‖) * ‖s₂‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = ‖y‖ := by rw [norm_star, hnorm_s2, one_mul, mul_one]
      calc ‖(p₁ : ℂ) • (star s₁ * y * s₁) + (p₂ : ℂ) • (star s₂ * y * s₂)‖
          ≤ ‖(p₁ : ℂ) • (star s₁ * y * s₁)‖ + ‖(p₂ : ℂ) • (star s₂ * y * s₂)‖ :=
            norm_add_le _ _
        _ ≤ p₁ * ‖y‖ + p₂ * ‖y‖ := add_le_add h1 h2
        _ = (p₁ + p₂) * ‖y‖ := by ring
        _ = ‖y‖ := by rw [hsum, one_mul]
    have hge : 1 ≤ ‖cuntzTransfer Φ p₁ p₂‖ := by
      have h := (cuntzTransfer Φ p₁ p₂).le_opNorm (1 : CuntzAlg)
      rw [hT1, norm_one, mul_one] at h
      exact h
    exact le_antisymm hle hge
  have hcp : ∃ (K : cuntzModel.Alg) (α : cuntzModel.Alg →⋆ₐ[ℂ] cuntzModel.Alg),
      cuntzTransfer Φ p₁ p₂ = stinespringOp (B := cuntzModel) K α :=
    stinespring_add (B := cuntzModel) _ _
      (stinespring_smul (B := cuntzModel) p₁ hp₁.le _ (stinespring_conj (B := cuntzModel) s₁))
      (stinespring_smul (B := cuntzModel) p₂ hp₂.le _ (stinespring_conj (B := cuntzModel) s₂))
  have hnot_mul : ¬ IsMultiplicativeMap (B := cuntzModel) (cuntzTransfer Φ p₁ p₂) := by
    intro hmul
    let e : CuntzAlg := s₁ * star s₁
    have he_idem : e * e = e := by
      dsimp only [e]
      calc s₁ * star s₁ * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by
            simp only [mul_assoc]
        _ = s₁ * star s₁ := by rw [hs1, mul_one]
    have hTe : cuntzTransfer Φ p₁ p₂ e = (p₁ : ℂ) • (1 : CuntzAlg) := by
      rw [hT_apply]
      have h1 : star s₁ * e * s₁ = 1 := by
        dsimp only [e]
        calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
              simp only [mul_assoc]
          _ = 1 := by rw [hs1, mul_one]
      have h2 : star s₂ * e * s₂ = 0 := by
        dsimp only [e]
        calc star s₂ * (s₁ * star s₁) * s₂ = (star s₂ * s₁) * star s₁ * s₂ := by
              simp only [mul_assoc]
          _ = 0 := by rw [hs21, zero_mul, zero_mul]
      rw [h1, h2, smul_zero, add_zero]
    have heq := congrArg (fun F : CuntzAlg →L[ℂ] CuntzAlg ↦ F e) (hmul e)
    change cuntzTransfer Φ p₁ p₂ (e * e) =
      cuntzTransfer Φ p₁ p₂ e * cuntzTransfer Φ p₁ p₂ e at heq
    rw [he_idem, hTe, smul_mul_smul_comm, mul_one] at heq
    have hdiff : ((p₁ : ℂ) - (p₁ : ℂ) * (p₁ : ℂ)) • (1 : CuntzAlg) = 0 := by
      rw [sub_smul, heq, sub_self]
    have hcoeff_ne : (p₁ : ℂ) - (p₁ : ℂ) * (p₁ : ℂ) ≠ 0 := by
      have hp1_lt1 : p₁ < 1 := by linarith
      have hr : p₁ - p₁ * p₁ ≠ 0 := by nlinarith
      exact_mod_cast hr
    exact one_ne_zero ((smul_eq_zero.mp hdiff).resolve_left hcoeff_ne)
  exact ⟨hT1, hstar, hnorm, hcp, hnot_mul⟩

private structure CuntzKmsData (p₁ p₂ : ℝ) where
  ωp : CuntzAlg →ₚ[ℂ] ℂ
  ω : StrongDual ℂ CuntzAlg
  σ : CuntzAlg →ₗ[ℂ] CuntzAlg
  S : Set CuntzAlg
  hω_coe : ∀ x : CuntzAlg, ω x = ωp x
  hω1 : ω 1 = 1
  hωs1 : ω (cuntzS1Alg * star cuntzS1Alg) = (p₁ : ℂ)
  hωs2 : ω (cuntzS2Alg * star cuntzS2Alg) = (p₂ : ℂ)
  hω_herm : IsHermitianFunctional (B := cuntzModel) ω
  hω_faith : IsFaithfulState (B := cuntzModel) ω
  hΦinv : cuntzSignAut.symm = cuntzSignAut
  hωΦ : ω.comp (starAlgHomCLM (B := cuntzModel) cuntzSignAut.toStarAlgHom) = ω
  hs1S : cuntzS1Alg ∈ S
  hs2S : cuntzS2Alg ∈ S
  hs1starS : star cuntzS1Alg ∈ S
  hσs1 : σ cuntzS1Alg = (p₁ : ℂ) • cuntzS1Alg
  hσs2 : σ cuntzS2Alg = (p₂ : ℂ) • cuntzS2Alg
  hσs1star : (p₁ : ℂ) • σ (star cuntzS1Alg) = star cuntzS1Alg
  hkms : ∀ a ∈ S, σ a ∈ S ∧ ∀ y : CuntzAlg, ω (a * y) = ω (y * σ a)
  hmulS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S ∧ σ (a * b) = σ a * σ b
  hΦS : ∀ a ∈ S, cuntzSignAut a ∈ S ∧ cuntzSignAut (σ a) = σ (cuntzSignAut a)

private theorem mkCuntzKmsData {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp_sum : p₁ + p₂ = 1) : Nonempty (CuntzKmsData p₁ p₂) := by
  have hgen := cuntzAlg_gen_closed
  rcases exists_two_fold_kms_state cuntzS1Alg_star_mul cuntzS2Alg_star_mul cuntzAlg_range_add
    hgen hp₁ hp₂ hp_sum with
    ⟨ωp, σ, S, hω1, hωs1, hωs2, _, _, hfaith, _, hs1S, hs2S, hs1starS, _, _, hσs1, hσs2, hσs1star,
      _, hkms, hmulS, hgauge, _, _⟩
  let ω : StrongDual ℂ CuntzAlg :=
    ωp.toLinearMap.mkContinuousOfExistsBound
      (by rcases ωp.exists_norm_apply_le with ⟨C, hC⟩; exact ⟨C, hC⟩)
  have hΦinv : cuntzSignAut.symm = cuntzSignAut := by
    apply StarAlgEquiv.ext
    intro x
    have h := congrArg cuntzSignAut.symm (cuntzSignAut_involutive x)
    simpa [cuntzSignAut.symm_apply_apply] using h.symm
  have hsign := hgauge (-1 : Circle) cuntzSignAut
    (by simpa [neg_one_smul] using cuntzSignAut_apply_s1)
    (by simpa [neg_one_smul] using cuntzSignAut_apply_s2)
  have hωΦ : ω.comp (starAlgHomCLM (B := cuntzModel) cuntzSignAut.toStarAlgHom) = ω := by
    apply ContinuousLinearMap.ext
    intro x
    exact hsign.1 x
  refine ⟨⟨ωp, ω, σ, S, fun _ ↦ rfl, hω1, hωs1, hωs2, fun x ↦ map_star ωp x,
    fun x hx h0 ↦ hfaith x hx h0, hΦinv, hωΦ, hs1S, hs2S, hs1starS, ?_, ?_, ?_, hkms, hmulS,
    hsign.2⟩⟩
  · rwa [hωs1] at hσs1
  · rwa [hωs2] at hσs2
  · rwa [hωs1] at hσs1star

/-- For any positive weights `p₁, p₂ > 0` with `p₁ + p₂ = 1`, the weighted KMS state `ω` and parity
`cuntzSignAut` make `cuntzTransfer cuntzSignAut p₁ p₂` the Krein adjoint of the non-surjective shift
`cuntzShift`, so `ym_krein_rgStep_transfer_euler_lagrange` holds with running element
`rgBeta cuntzShift (leftMulCLM (s₁ * star s₂)) ≠ 0`. -/
theorem exists_cuntzShift_kms_krein_euler_lagrange {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp_sum : p₁ + p₂ = 1) :
    ∃ ω : StrongDual ℂ CuntzAlg,
      IsHermitianFunctional (B := cuntzModel) ω ∧
      IsFaithfulState (B := cuntzModel) ω ∧
      IsKreinAdjoint (B := cuntzModel) ω cuntzSignAut
        (starAlgHomCLM (B := cuntzModel) cuntzShift) (cuntzTransfer cuntzSignAut p₁ p₂) ∧
      (∀ (L A : CuntzAlg →L[ℂ] CuntzAlg),
        IsKreinAdjoint (B := cuntzModel) ω cuntzSignAut L L →
        ∀ x : CuntzAlg,
          (∀ H : CuntzAlg →L[ℂ] CuntzAlg,
            ω ((star (rgBeta (B := cuntzModel) cuntzShift (leftMulCLM (B := cuntzModel) (A x)) 1) :
                  CuntzAlg) *
                cuntzSignAut (L (rgBeta (B := cuntzModel) cuntzShift
                  (leftMulCLM (B := cuntzModel) (H 1)) 1))) +
              ω ((star (rgBeta (B := cuntzModel) cuntzShift
                  (leftMulCLM (B := cuntzModel) (H 1)) 1) : CuntzAlg) *
                cuntzSignAut (L (rgBeta (B := cuntzModel) cuntzShift
                  (leftMulCLM (B := cuntzModel) (A x)) 1))) = 0) ↔
            (cuntzTransfer cuntzSignAut p₁ p₂ - 1)
              (L (rgBeta (B := cuntzModel) cuntzShift
                (leftMulCLM (B := cuntzModel) (A x)) 1)) = 0) ∧
      rgBeta (B := cuntzModel) cuntzShift
        (leftMulCLM (B := cuntzModel) (cuntzS1Alg * star cuntzS2Alg)) ≠ 0 := by
  obtain ⟨K⟩ := mkCuntzKmsData hp₁ hp₂ hp_sum
  have hkms1 : ∀ y : CuntzAlg, K.ω (cuntzS1Alg * y) = (p₁ : ℂ) * K.ω (y * cuntzS1Alg) := fun y ↦ by
    rw [(K.hkms cuntzS1Alg K.hs1S).2 y, K.hσs1, mul_smul_comm, map_smul, smul_eq_mul]
  have hkms2 : ∀ y : CuntzAlg, K.ω (cuntzS2Alg * y) = (p₂ : ℂ) * K.ω (y * cuntzS2Alg) := fun y ↦ by
    rw [(K.hkms cuntzS2Alg K.hs2S).2 y, K.hσs2, mul_smul_comm, map_smul, smul_eq_mul]
  have hT : IsKreinAdjoint (B := cuntzModel) K.ω cuntzSignAut
      (starAlgHomCLM (B := cuntzModel) cuntzShift) (cuntzTransfer cuntzSignAut p₁ p₂) :=
    isKreinAdjoint_cuntzShift K.ω cuntzSignAut p₁ p₂ K.hΦinv hkms1 hkms2
  refine ⟨K.ω, K.hω_herm, K.hω_faith, hT, ?_, cuntzDir_retarded_rg_running.2.2⟩
  intro L A hL_symm x
  exact ym_krein_rgStep_transfer_euler_lagrange (B := cuntzModel) K.ω cuntzSignAut cuntzShift
    (cuntzTransfer cuntzSignAut p₁ p₂) L A hT hL_symm K.hΦinv K.hωΦ K.hω_herm K.hω_faith x

/-- For any faithful `ω` and any `V` satisfying `IsKmsAnalyticPair ω U V`,
`kmsTranslate ω U = V`. -/
noncomputable def kmsTranslate {B : BoundedSystem.{u}} (ω : StrongDual ℂ B.Alg)
    (U : B.Alg →L[ℂ] B.Alg) : B.Alg →L[ℂ] B.Alg := by
  classical
  exact if h : ∃ V : B.Alg →L[ℂ] B.Alg, IsKmsAnalyticPair ω U V then Classical.choose h else U

/-- Whenever `U` has a KMS modular translate for `ω`, `kmsTranslate ω U` satisfies
`IsKmsAnalyticPair ω U (kmsTranslate ω U)`. -/
theorem kmsTranslate_spec {B : BoundedSystem.{u}} (ω : StrongDual ℂ B.Alg)
    (U : B.Alg →L[ℂ] B.Alg) (h : ∃ V : B.Alg →L[ℂ] B.Alg, IsKmsAnalyticPair ω U V) :
    IsKmsAnalyticPair ω U (kmsTranslate ω U) := by
  classical
  unfold kmsTranslate
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- In any faithful state `ω`, `kmsTranslate ω U` equals every operator `V` satisfying
`IsKmsAnalyticPair ω U V`. -/
theorem kmsTranslate_eq_of_faithful {B : BoundedSystem.{u}} (ω : StrongDual ℂ B.Alg)
    (U V : B.Alg →L[ℂ] B.Alg) (hω_faith : IsFaithfulState ω)
    (hKMS : IsKmsAnalyticPair ω U V) :
    kmsTranslate ω U = V := by
  apply ContinuousLinearMap.ext
  intro x
  exact kms_modular_unique_of_faithful ω U (kmsTranslate ω U) V hω_faith
    (kmsTranslate_spec ω U ⟨V, hKMS⟩) hKMS x

/-- For any positive weights `p₁ + p₂ = 1`, the weighted KMS state `ω`, parity `cuntzSignAut`,
derivation `D = adOp (s₁ * star s₁)`, rank-one potential `A x = ω x • (s₁ * star s₂)`, and
canonical modular translate `V = kmsTranslate ω (D.comp A) = (p₂ / p₁) • (D.comp A)` satisfy
`IsKmsAnalyticPair ω (D.comp A) V` and `IsPhiPosRescalePair cuntzSignAut W (D.comp A) V` (with
`W = leftMulCLM (√(p₂/p₁) • 1)`), yielding nonzero field strength `D (A 1) = s₁ * star s₂ ≠ 0` and
positive backreaction source
`D (A 1) * cuntzSignAut (star (V 1)) = (p₂ / p₁) • (s₁ * star s₁) ≥ 0`. -/
theorem exists_cuntz_fieldDep_backreaction_nonvacuous {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp_sum : p₁ + p₂ = 1) :
    ∃ (ω : StrongDual ℂ CuntzAlg)
      (D D' A V W : CuntzAlg →L[ℂ] CuntzAlg),
      IsHermitianFunctional (B := cuntzModel) ω ∧
      IsFaithfulState (B := cuntzModel) ω ∧
      D 1 = 0 ∧
      IsKreinAdjoint (B := cuntzModel) ω cuntzSignAut D D' ∧
      IsKmsAnalyticPair (B := cuntzModel) ω (D.comp A) V ∧
      kmsTranslate (B := cuntzModel) ω (D.comp A) = ((p₂ / p₁ : ℝ) : ℂ) • (D.comp A) ∧
      IsPhiPosRescalePair (B := cuntzModel) cuntzSignAut W (D.comp A) V ∧
      D (A 1) = cuntzS1Alg * star cuntzS2Alg ∧
      D (A 1) ≠ 0 ∧
      D (A 1) * cuntzSignAut (star (V 1)) =
        ((p₂ / p₁ : ℝ) : ℂ) • (cuntzS1Alg * star cuntzS1Alg) ∧
      (0 : CuntzAlg) ≤ D (A 1) * cuntzSignAut (star (V 1)) ∧
      D (A 1) * cuntzSignAut (star (V 1)) ≠ 0 := by
  obtain ⟨K⟩ := mkCuntzKmsData hp₁ hp₂ hp_sum
  let u : CuntzAlg := cuntzS1Alg * star cuntzS1Alg
  let e : CuntzAlg := cuntzS1Alg * star cuntzS2Alg
  let U : CuntzAlg →L[ℂ] CuntzAlg := K.ω.smulRight u
  let D : CuntzAlg →L[ℂ] CuntzAlg := adOp (B := cuntzModel) (U 1)
  let D' : CuntzAlg →L[ℂ] CuntzAlg := kmsKreinAdOp (B := cuntzModel) cuntzSignAut U U 1
  let A : CuntzAlg →L[ℂ] CuntzAlg := K.ω.smulRight e
  let V : CuntzAlg →L[ℂ] CuntzAlg := ((p₂ / p₁ : ℝ) : ℂ) • (D.comp A)
  let W : CuntzAlg →L[ℂ] CuntzAlg :=
    leftMulCLM (B := cuntzModel) (((Real.sqrt (p₂ / p₁) : ℝ) : ℂ) • (1 : CuntzAlg))
  have hU1 : U 1 = u := by
    change K.ω 1 • u = u
    rw [K.hω1, one_smul]
  have hD1 : D 1 = 0 := by change U 1 * 1 - 1 * U 1 = 0; simp
  have hp1_ne : (p₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp₁)
  have hσ1s : K.σ (star cuntzS1Alg) = (p₁ : ℂ)⁻¹ • star cuntzS1Alg := by
    have h := congrArg ((p₁ : ℂ)⁻¹ • ·) K.hσs1star
    rw [smul_smul, inv_mul_cancel₀ hp1_ne, one_smul] at h
    exact h
  have hu_pair := K.hmulS cuntzS1Alg K.hs1S (star cuntzS1Alg) K.hs1starS
  have hu_mem : u ∈ K.S := hu_pair.1
  have hu_star : star u = u := by dsimp only [u]; rw [star_mul, star_star]
  have hσ_u : K.σ u = u := by
    change K.σ (cuntzS1Alg * star cuntzS1Alg) = cuntzS1Alg * star cuntzS1Alg
    rw [hu_pair.2, K.hσs1, hσ1s, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hp1_ne, one_smul]
  have hKMS_U : IsKmsAnalyticPair (B := cuntzModel) K.ω U U := fun (x : CuntzAlg) ↦ by
    apply ContinuousLinearMap.ext
    intro (y : CuntzAlg)
    change K.ω (star (K.ω x • u) * y) = K.ω (y * star (K.ω x • u))
    rw [star_smul, hu_star, smul_mul_assoc, map_smul, mul_smul_comm, map_smul]
    have h := (K.hkms u hu_mem).2 y
    rw [hσ_u] at h
    exact congrArg (star (K.ω x) • ·) h
  have hadj : IsKreinAdjoint (B := cuntzModel) K.ω cuntzSignAut D D' :=
    isKreinAdjoint_adOp_kms (B := cuntzModel) K.ω cuntzSignAut U U K.hΦinv hKMS_U 1
  have hDe : D e = e := by
    change U 1 * e - e * U 1 = e
    rw [hU1]
    dsimp only [u, e]
    have h1 : (cuntzS1Alg * star cuntzS1Alg) * (cuntzS1Alg * star cuntzS2Alg) =
        cuntzS1Alg * star cuntzS2Alg := by
      calc (cuntzS1Alg * star cuntzS1Alg) * (cuntzS1Alg * star cuntzS2Alg)
          = cuntzS1Alg * (star cuntzS1Alg * cuntzS1Alg) * star cuntzS2Alg := by
              simp only [mul_assoc]
        _ = cuntzS1Alg * star cuntzS2Alg := by rw [cuntzS1Alg_star_mul, mul_one]
    have h2 : (cuntzS1Alg * star cuntzS2Alg) * (cuntzS1Alg * star cuntzS1Alg) = 0 := by
      have h21 : star cuntzS2Alg * cuntzS1Alg = 0 := by
        have h := congrArg star cuntzS1Alg_star_mul_S2
        simpa only [star_mul, star_star, star_zero] using h
      calc (cuntzS1Alg * star cuntzS2Alg) * (cuntzS1Alg * star cuntzS1Alg)
          = cuntzS1Alg * (star cuntzS2Alg * cuntzS1Alg) * star cuntzS1Alg := by
              simp only [mul_assoc]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    rw [h1, h2, sub_zero]
  have hDA : ∀ x : CuntzAlg, (D.comp A) x = K.ω x • e := fun x ↦ by
    change D (K.ω x • e) = K.ω x • e
    rw [map_smul, hDe]
  have hV_star : ∀ x : CuntzAlg,
      star (V x) = ((p₂ / p₁ : ℝ) : ℂ) • star ((D.comp A) x) := fun x ↦ by
    change star (((p₂ / p₁ : ℝ) : ℂ) • (D.comp A) x) = _
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  have hestar_mem : star e ∈ K.S := by
    have hse : star e = cuntzS2Alg * star cuntzS1Alg := by
      dsimp only [e]; rw [star_mul, star_star]
    rw [hse]
    exact (K.hmulS cuntzS2Alg K.hs2S (star cuntzS1Alg) K.hs1starS).1
  have hσ_estar : K.σ (star e) = ((p₂ / p₁ : ℝ) : ℂ) • star e := by
    have hse : star e = cuntzS2Alg * star cuntzS1Alg := by
      dsimp only [e]; rw [star_mul, star_star]
    rw [hse, (K.hmulS cuntzS2Alg K.hs2S (star cuntzS1Alg) K.hs1starS).2, K.hσs2, hσ1s,
      smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_div, div_eq_mul_inv]
  have hKMS_f : IsKmsAnalyticPair (B := cuntzModel) K.ω (D.comp A) V := fun (x : CuntzAlg) ↦ by
    apply ContinuousLinearMap.ext
    intro (y : CuntzAlg)
    change K.ω (star ((D.comp A) x) * y) = K.ω (y * star (V x))
    rw [hV_star x, hDA x, star_smul, smul_mul_assoc, map_smul, smul_comm, mul_smul_comm, map_smul]
    have h := (K.hkms (star e) hestar_mem).2 y
    rw [hσ_estar] at h
    exact congrArg (star (K.ω x) • ·) h
  have hΦ_estar : cuntzSignAut (star e) = star e := by
    dsimp only [e]
    rw [star_mul, star_star, map_mul, map_star, cuntzSignAut_apply_s2, cuntzSignAut_apply_s1,
      star_neg, neg_mul, mul_neg, neg_neg]
  have hWsq : star (W 1) * W 1 = ((p₂ / p₁ : ℝ) : ℂ) • (1 : CuntzAlg) := by
    have hW1 : W 1 = ((Real.sqrt (p₂ / p₁) : ℝ) : ℂ) • (1 : CuntzAlg) := by
      change (((Real.sqrt (p₂ / p₁) : ℝ) : ℂ) • (1 : CuntzAlg)) * 1 = _
      rw [mul_one]
    rw [hW1, star_smul, star_one, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
      mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (le_of_lt hp₂) (le_of_lt hp₁))]
  have hpos_range : IsPhiPosRescalePair (B := cuntzModel) cuntzSignAut W (D.comp A) V := by
    intro (a : CuntzAlg)
    change cuntzSignAut (star (V a)) = (star (W 1) * W 1) * star ((D.comp A) a)
    rw [hV_star a, hDA a, hWsq, star_smul, map_smul, map_smul, hΦ_estar, smul_mul_assoc, one_mul]
  have hDA1 : D (A 1) = e := by
    have h := hDA 1
    change D (A 1) = K.ω 1 • e at h
    rwa [K.hω1, one_smul] at h
  have he_ne : e ≠ 0 := by
    intro h0
    have h1 : star cuntzS1Alg * (e * cuntzS2Alg) = 1 := by
      dsimp only [e]
      calc star cuntzS1Alg * (cuntzS1Alg * star cuntzS2Alg * cuntzS2Alg)
          = (star cuntzS1Alg * cuntzS1Alg) * (star cuntzS2Alg * cuntzS2Alg) := by
              simp only [mul_assoc]
        _ = 1 := by rw [cuntzS1Alg_star_mul, cuntzS2Alg_star_mul, mul_one]
    rw [h0, zero_mul, mul_zero] at h1
    exact zero_ne_one h1
  have hΘ_eq : D (A 1) * cuntzSignAut (star (V 1)) =
      ((p₂ / p₁ : ℝ) : ℂ) • (cuntzS1Alg * star cuntzS1Alg) := by
    rw [hV_star 1, ContinuousLinearMap.comp_apply, hDA1, map_smul, hΦ_estar, mul_smul_comm]
    congr 1
    dsimp only [e]
    calc (cuntzS1Alg * star cuntzS2Alg) * star (cuntzS1Alg * star cuntzS2Alg)
        = cuntzS1Alg * (star cuntzS2Alg * cuntzS2Alg) * star cuntzS1Alg := by
            rw [star_mul, star_star]; simp only [mul_assoc]
      _ = cuntzS1Alg * star cuntzS1Alg := by rw [cuntzS2Alg_star_mul, mul_one]
  have hΘ_pos : (0 : CuntzAlg) ≤ D (A 1) * cuntzSignAut (star (V 1)) :=
    backreaction_source_nonneg_of_posRescalePair (B := cuntzModel) cuntzSignAut W
      (D.comp A) V hpos_range 1
  have hΘ_ne : D (A 1) * cuntzSignAut (star (V 1)) ≠ 0 := by
    rw [hΘ_eq]
    intro h0
    have hratio_ne : ((p₂ / p₁ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos hp₂ hp₁))
    have hu0 : cuntzS1Alg * star cuntzS1Alg = 0 := (smul_eq_zero.mp h0).resolve_left hratio_ne
    have h1 : star cuntzS1Alg * (cuntzS1Alg * star cuntzS1Alg) * cuntzS1Alg = 1 := by
      calc star cuntzS1Alg * (cuntzS1Alg * star cuntzS1Alg) * cuntzS1Alg
          = (star cuntzS1Alg * cuntzS1Alg) * (star cuntzS1Alg * cuntzS1Alg) := by
              simp only [mul_assoc]
        _ = 1 := by rw [cuntzS1Alg_star_mul, mul_one]
    rw [hu0, mul_zero, zero_mul] at h1
    exact zero_ne_one h1
  have htrans : kmsTranslate (B := cuntzModel) K.ω (D.comp A) =
      ((p₂ / p₁ : ℝ) : ℂ) • (D.comp A) :=
    kmsTranslate_eq_of_faithful (B := cuntzModel) K.ω (D.comp A) V K.hω_faith hKMS_f
  exact ⟨K.ω, D, D', A, V, W, K.hω_herm, K.hω_faith, hD1, hadj, hKMS_f, htrans, hpos_range, hDA1,
    by rw [hDA1]; exact he_ne, hΘ_eq, hΘ_pos, hΘ_ne⟩

/-- Internal Stinespring complete positivity (`stinespringOp`) of `twoSidedSubordSemigroup S A`
on `cuntzModel`. -/
theorem twoSidedSubordSemigroup_completely_positive
    (S : cuntzModel.Alg →L[ℂ] cuntzModel.Alg) {A : cuntzModel.Alg}
    (hL1 : ‖(leftMulCLM (B := cuntzModel) (holoEvol (B := cuntzModel) (-S A))).comp
      (leftMulCLM (B := cuntzModel) A)‖ < 1)
    : ∃ (K : cuntzModel.Alg) (α : cuntzModel.Alg →⋆ₐ[ℂ] cuntzModel.Alg),
        twoSidedSubordSemigroup (B := cuntzModel) S A = stinespringOp (B := cuntzModel) K α :=
  ⟨_, _, twoSidedSubordSemigroup_stinespring (B := cuntzModel) S hL1⟩

/-- For any `0 < t < 1`, `A = (I * t) • 1` and `S = -(π / (2t)) • 1` satisfy `hL1`, `star A = -A`,
and `star (holoEvol (S A)) = -holoEvol (S A)`, yielding an unconditionally unital, contractive,
multiplicative, internal Stinespring (`stinespringOp`) channel. -/
theorem exists_twoSidedSubordSemigroup_skew_channel_nonvacuous {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ (S : cuntzModel.Alg →L[ℂ] cuntzModel.Alg) (A : cuntzModel.Alg),
      ‖(leftMulCLM (B := cuntzModel) (holoEvol (B := cuntzModel) (-S A))).comp
        (leftMulCLM (B := cuntzModel) A)‖ < 1 ∧
      star A = -A ∧
      star (holoEvol (B := cuntzModel) (S A)) = -holoEvol (B := cuntzModel) (S A) ∧
      twoSidedSubordSemigroup (B := cuntzModel) S A 1 = 1 ∧
      ‖twoSidedSubordSemigroup (B := cuntzModel) S A‖ = 1 ∧
      IsMultiplicativeMap (B := cuntzModel) (twoSidedSubordSemigroup (B := cuntzModel) S A) ∧
      ∃ (K : cuntzModel.Alg) (α : cuntzModel.Alg →⋆ₐ[ℂ] cuntzModel.Alg),
        twoSidedSubordSemigroup (B := cuntzModel) S A = stinespringOp (B := cuntzModel) K α := by
  let A : cuntzModel.Alg := (Complex.I * (t : ℂ)) • (1 : cuntzModel.Alg)
  let S : cuntzModel.Alg →L[ℂ] cuntzModel.Alg :=
    ((-(Real.pi / (2 * t)) : ℝ) : ℂ) • (1 : cuntzModel.Alg →L[ℂ] cuntzModel.Alg)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have hSA_eq : S A = (-(((Real.pi : ℂ) / 2) * Complex.I)) • (1 : cuntzModel.Alg) := by
    change ((-(Real.pi / (2 * t)) : ℝ) : ℂ) • ((Complex.I * (t : ℂ)) • (1 : cuntzModel.Alg)) = _
    rw [smul_smul]
    congr 1
    push_cast
    field_simp [ht_ne]
  have hholo_alg : ∀ z : ℂ, holoEvol (B := cuntzModel) (z • (1 : cuntzModel.Alg)) =
      Complex.exp (-z) • (1 : cuntzModel.Alg) := fun z ↦ by
    unfold holoEvol
    rw [← neg_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
    let _ : Module ℚ cuntzModel.Alg := Module.compHom cuntzModel.Alg (algebraMap ℚ ℂ)
    let _ : IsScalarTower ℚ ℂ cuntzModel.Alg := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let _ : NormedAlgebra ℚ cuntzModel.Alg := NormedAlgebra.restrictScalars ℚ ℂ cuntzModel.Alg
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.map_exp (algebraMap ℂ cuntzModel.Alg)
      (continuous_algebraMap ℂ cuntzModel.Alg) (-z)).symm
  have hholo_SA : holoEvol (B := cuntzModel) (S A) = Complex.I • (1 : cuntzModel.Alg) := by
    rw [hSA_eq, hholo_alg, neg_neg, Complex.exp_mul_I, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    simp
  have hholo_negSA : holoEvol (B := cuntzModel) (-S A) = (-Complex.I) • (1 : cuntzModel.Alg) := by
    have hneg : -S A = (((Real.pi : ℂ) / 2) * Complex.I) • (1 : cuntzModel.Alg) := by
      rw [hSA_eq, ← neg_smul, neg_neg]
    rw [hneg, hholo_alg, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  have hA_skew : star A = -A := by
    dsimp only [A]
    rw [star_smul, star_one, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul, neg_smul]
  have hSA_skew :
      star (holoEvol (B := cuntzModel) (S A)) = -holoEvol (B := cuntzModel) (S A) := by
    rw [hholo_SA, star_smul, star_one, Complex.star_def, Complex.conj_I, neg_smul]
  have hL1 : ‖(leftMulCLM (B := cuntzModel) (holoEvol (B := cuntzModel) (-S A))).comp
      (leftMulCLM (B := cuntzModel) A)‖ < 1 := by
    have hcomp : (leftMulCLM (B := cuntzModel) (holoEvol (B := cuntzModel) (-S A))).comp
        (leftMulCLM (B := cuntzModel) A) =
        (t : ℂ) • (1 : cuntzModel.Alg →L[ℂ] cuntzModel.Alg) := by
      apply ContinuousLinearMap.ext
      intro x
      change holoEvol (B := cuntzModel) (-S A) * (A * x) = (t : ℂ) • x
      rw [hholo_negSA]
      dsimp only [A]
      rw [smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, smul_smul, ← mul_assoc, neg_mul,
        Complex.I_mul_I, neg_neg, one_mul]
    rw [hcomp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    change t * ‖ContinuousLinearMap.id ℂ cuntzModel.Alg‖ < 1
    rw [ContinuousLinearMap.norm_id, mul_one]
    exact ht1
  have hch := levySubordSemigroup_schrodinger_heisenberg_channel (B := cuntzModel) S hL1
  rcases hch.2.2.2 hA_skew hSA_skew with ⟨hT1, hTnorm, hTmul, _⟩
  exact ⟨S, A, hL1, hA_skew, hSA_skew, hT1, hTnorm, hTmul,
    twoSidedSubordSemigroup_completely_positive S hL1⟩

private noncomputable def cuntzGenWord : List Bool → CuntzAlg
  | [] => 1
  | false :: u => cuntzS1Alg * cuntzGenWord u
  | true :: u => cuntzS2Alg * cuntzGenWord u

private theorem cuntzGenWord_append (u v : List Bool) :
    cuntzGenWord (u ++ v) = cuntzGenWord u * cuntzGenWord v := by
  induction u with
  | nil => simp [cuntzGenWord]
  | cons a u ih =>
    cases a <;> simp [cuntzGenWord, ih, mul_assoc]

private theorem cuntzGenWord_norm_le_one (u : List Bool) : ‖cuntzGenWord u‖ ≤ 1 := by
  have hns1 : ‖cuntzS1Alg‖ = 1 := by
    have hsq : ‖cuntzS1Alg‖ * ‖cuntzS1Alg‖ = 1 := by
      have hcs : ‖star cuntzS1Alg * cuntzS1Alg‖ = ‖cuntzS1Alg‖ * ‖cuntzS1Alg‖ :=
        CStarRing.norm_star_mul_self
      rw [cuntzS1Alg_star_mul, norm_one] at hcs
      exact hcs.symm
    nlinarith [norm_nonneg cuntzS1Alg]
  have hns2 : ‖cuntzS2Alg‖ = 1 := by
    have hsq : ‖cuntzS2Alg‖ * ‖cuntzS2Alg‖ = 1 := by
      have hcs : ‖star cuntzS2Alg * cuntzS2Alg‖ = ‖cuntzS2Alg‖ * ‖cuntzS2Alg‖ :=
        CStarRing.norm_star_mul_self
      rw [cuntzS2Alg_star_mul, norm_one] at hcs
      exact hcs.symm
    nlinarith [norm_nonneg cuntzS2Alg]
  induction u with
  | nil => simp [cuntzGenWord]
  | cons a u ih =>
    cases a
    · calc ‖cuntzS1Alg * cuntzGenWord u‖ ≤ ‖cuntzS1Alg‖ * ‖cuntzGenWord u‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by rw [hns1]; exact mul_le_mul_of_nonneg_left ih zero_le_one
        _ = 1 := one_mul 1
    · calc ‖cuntzS2Alg * cuntzGenWord u‖ ≤ ‖cuntzS2Alg‖ * ‖cuntzGenWord u‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by rw [hns2]; exact mul_le_mul_of_nonneg_left ih zero_le_one
        _ = 1 := one_mul 1

private theorem cuntzGenWord_star_mul_word (v u : List Bool) :
    (∃ u' v' : List Bool,
      star (cuntzGenWord v) * cuntzGenWord u = cuntzGenWord u' * star (cuntzGenWord v')) ∨
    star (cuntzGenWord v) * cuntzGenWord u = 0 := by
  induction v generalizing u with
  | nil =>
    left
    exact ⟨u, [], by simp [cuntzGenWord]⟩
  | cons a v ih =>
    cases u with
    | nil =>
      left
      exact ⟨[], a :: v, by simp [cuntzGenWord]⟩
    | cons b u =>
      cases a <;> cases b
      · have h : star (cuntzGenWord (false :: v)) * cuntzGenWord (false :: u) =
            star (cuntzGenWord v) * cuntzGenWord u := by
          simp only [cuntzGenWord, star_mul, mul_assoc]
          rw [← mul_assoc (star cuntzS1Alg) cuntzS1Alg, cuntzS1Alg_star_mul, one_mul]
        rw [h]
        exact ih u
      · right
        simp only [cuntzGenWord, star_mul, mul_assoc]
        rw [← mul_assoc (star cuntzS1Alg) cuntzS2Alg, cuntzS1Alg_star_mul_S2, zero_mul, mul_zero]
      · right
        simp only [cuntzGenWord, star_mul, mul_assoc]
        rw [← mul_assoc (star cuntzS2Alg) cuntzS1Alg, cuntzS2Alg_star_mul_S1, zero_mul, mul_zero]
      · have h : star (cuntzGenWord (true :: v)) * cuntzGenWord (true :: u) =
            star (cuntzGenWord v) * cuntzGenWord u := by
          simp only [cuntzGenWord, star_mul, mul_assoc]
          rw [← mul_assoc (star cuntzS2Alg) cuntzS2Alg, cuntzS2Alg_star_mul, one_mul]
        rw [h]
        exact ih u

private theorem cuntzGenWord_span_dense :
    (Submodule.span ℂ
      {x : CuntzAlg | ∃ u v : List Bool, x = cuntzGenWord u * star (cuntzGenWord v)} :
      Submodule ℂ CuntzAlg).topologicalClosure = ⊤ := by
  let G : Set CuntzAlg := {x | ∃ u v : List Bool, x = cuntzGenWord u * star (cuntzGenWord v)}
  let M : Submodule ℂ CuntzAlg := Submodule.span ℂ G
  have hM_mul_gen : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ M := by
    rintro x ⟨u, v, rfl⟩ y ⟨u', v', rfl⟩
    rcases cuntzGenWord_star_mul_word v u' with ⟨u'', v'', hmid⟩ | hzero
    · have hprod : (cuntzGenWord u * star (cuntzGenWord v)) *
          (cuntzGenWord u' * star (cuntzGenWord v')) =
          cuntzGenWord (u ++ u'') * star (cuntzGenWord (v' ++ v'')) := by
        calc (cuntzGenWord u * star (cuntzGenWord v)) *
              (cuntzGenWord u' * star (cuntzGenWord v'))
            = cuntzGenWord u * (star (cuntzGenWord v) * cuntzGenWord u') *
                star (cuntzGenWord v') := by simp only [mul_assoc]
          _ = cuntzGenWord u * (cuntzGenWord u'' * star (cuntzGenWord v'')) *
                star (cuntzGenWord v') := by rw [hmid]
          _ = (cuntzGenWord u * cuntzGenWord u'') *
                (star (cuntzGenWord v'') * star (cuntzGenWord v')) := by simp only [mul_assoc]
          _ = cuntzGenWord (u ++ u'') * star (cuntzGenWord (v' ++ v'')) := by
              rw [← cuntzGenWord_append, ← star_mul, ← cuntzGenWord_append]
      rw [hprod]
      exact Submodule.subset_span ⟨u ++ u'', v' ++ v'', rfl⟩
    · have hprod : (cuntzGenWord u * star (cuntzGenWord v)) *
          (cuntzGenWord u' * star (cuntzGenWord v')) = 0 := by
        calc (cuntzGenWord u * star (cuntzGenWord v)) *
              (cuntzGenWord u' * star (cuntzGenWord v'))
            = cuntzGenWord u * (star (cuntzGenWord v) * cuntzGenWord u') *
                star (cuntzGenWord v') := by simp only [mul_assoc]
          _ = 0 := by rw [hzero, mul_zero, zero_mul]
      rw [hprod]
      exact M.zero_mem
  have hM_mul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ ↦ ∀ y ∈ M, x * y ∈ M) ?_ ?_ ?_ ?_ hx
    · intro x hxG y hy
      refine Submodule.span_induction (p := fun y _ ↦ x * y ∈ M) ?_ ?_ ?_ ?_ hy
      · intro y hyG; exact hM_mul_gen x hxG y hyG
      · rw [mul_zero]; exact M.zero_mem
      · intro a b _ _ ha hb; rw [mul_add]; exact M.add_mem ha hb
      · intro c a _ ha; rw [mul_smul_comm]; exact M.smul_mem c ha
    · intro y _; rw [zero_mul]; exact M.zero_mem
    · intro a b _ _ ha hb y hy; rw [add_mul]; exact M.add_mem (ha y hy) (hb y hy)
    · intro c a _ ha y hy; rw [smul_mul_assoc]; exact M.smul_mem c (ha y hy)
  have hM_star : ∀ x ∈ M, star x ∈ M := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ ↦ star x ∈ M) ?_ ?_ ?_ ?_ hx
    · rintro x ⟨u, v, rfl⟩
      rw [star_mul, star_star]
      exact Submodule.subset_span ⟨v, u, rfl⟩
    · rw [star_zero]; exact M.zero_mem
    · intro a b _ _ ha hb; rw [star_add]; exact M.add_mem ha hb
    · intro c a _ ha; rw [star_smul]; exact M.smul_mem (star c) ha
  have hM_one : (1 : CuntzAlg) ∈ M :=
    Submodule.subset_span ⟨[], [], by simp [cuntzGenWord]⟩
  let MAlg : StarSubalgebra ℂ CuntzAlg :=
    { carrier := M
      add_mem' := fun hx hy ↦ M.add_mem hx hy
      zero_mem' := M.zero_mem
      one_mem' := hM_one
      mul_mem' := fun hx hy ↦ hM_mul _ hx _ hy
      algebraMap_mem' := fun z ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem z hM_one
      star_mem' := fun hx ↦ hM_star _ hx }
  have hM_dense : MAlg.topologicalClosure = ⊤ := by
    have hadj : StarAlgebra.adjoin ℂ ({cuntzS1Alg, cuntzS2Alg} : Set CuntzAlg) ≤ MAlg := by
      rw [StarAlgebra.adjoin_le_iff]
      rintro x (rfl | rfl)
      · exact Submodule.subset_span ⟨[false], [], by simp [cuntzGenWord]⟩
      · exact Submodule.subset_span ⟨[true], [], by simp [cuntzGenWord]⟩
    have hcl := StarSubalgebra.topologicalClosure_mono hadj
    rw [cuntzAlg_topClosure_adjoin] at hcl
    exact top_unique hcl
  ext y
  constructor
  · intro _; trivial
  · intro _
    have hy : y ∈ MAlg.topologicalClosure := by rw [hM_dense]; trivial
    exact hy

private theorem cuntzTransfer_signAut_monom_step (p₁ p₂ : ℝ) (a b : Bool) (u v : List Bool) :
    cuntzTransfer cuntzSignAut p₁ p₂ (cuntzGenWord (a :: u) * star (cuntzGenWord (b :: v))) =
      if a = b then
        (if a then (p₂ : ℂ) else (p₁ : ℂ)) • (cuntzGenWord u * star (cuntzGenWord v))
      else 0 := by
  rw [cuntzTransfer_signAut]
  cases a <;> cases b
  · simp only [cuntzGenWord, star_mul, ↓reduceIte, Bool.false_eq_true]
    have h1 : star cuntzS1Alg * (cuntzS1Alg * cuntzGenWord u *
        (star (cuntzGenWord v) * star cuntzS1Alg)) * cuntzS1Alg =
        cuntzGenWord u * star (cuntzGenWord v) := by
      simp only [mul_assoc, cuntzS1Alg_star_mul, mul_one]
      rw [← mul_assoc (star cuntzS1Alg) cuntzS1Alg, cuntzS1Alg_star_mul, one_mul]
    have h2 : star cuntzS2Alg * (cuntzS1Alg * cuntzGenWord u *
        (star (cuntzGenWord v) * star cuntzS1Alg)) * cuntzS2Alg = 0 := by
      simp only [mul_assoc]
      rw [← mul_assoc (star cuntzS2Alg) cuntzS1Alg, cuntzS2Alg_star_mul_S1, zero_mul]
    rw [h1, h2, smul_zero, add_zero]
  · simp only [cuntzGenWord, star_mul, Bool.false_eq_true, ↓reduceIte]
    have h1 : star cuntzS1Alg * (cuntzS1Alg * cuntzGenWord u *
        (star (cuntzGenWord v) * star cuntzS2Alg)) * cuntzS1Alg = 0 := by
      simp only [mul_assoc, cuntzS2Alg_star_mul_S1, mul_zero]
    have h2 : star cuntzS2Alg * (cuntzS1Alg * cuntzGenWord u *
        (star (cuntzGenWord v) * star cuntzS2Alg)) * cuntzS2Alg = 0 := by
      simp only [mul_assoc]
      rw [← mul_assoc (star cuntzS2Alg) cuntzS1Alg, cuntzS2Alg_star_mul_S1, zero_mul]
    rw [h1, h2, smul_zero, smul_zero, add_zero]
  · simp only [cuntzGenWord, star_mul, Bool.true_eq_false, ↓reduceIte]
    have h1 : star cuntzS1Alg * (cuntzS2Alg * cuntzGenWord u *
        (star (cuntzGenWord v) * star cuntzS1Alg)) * cuntzS1Alg = 0 := by
      simp only [mul_assoc]
      rw [← mul_assoc (star cuntzS1Alg) cuntzS2Alg, cuntzS1Alg_star_mul_S2, zero_mul]
    have h2 : star cuntzS2Alg * (cuntzS2Alg * cuntzGenWord u *
        (star (cuntzGenWord v) * star cuntzS1Alg)) * cuntzS2Alg = 0 := by
      simp only [mul_assoc, cuntzS1Alg_star_mul_S2, mul_zero]
    rw [h1, h2, smul_zero, smul_zero, add_zero]
  · simp only [cuntzGenWord, star_mul, ↓reduceIte]
    have h1 : star cuntzS1Alg * (cuntzS2Alg * cuntzGenWord u *
        (star (cuntzGenWord v) * star cuntzS2Alg)) * cuntzS1Alg = 0 := by
      simp only [mul_assoc]
      rw [← mul_assoc (star cuntzS1Alg) cuntzS2Alg, cuntzS1Alg_star_mul_S2, zero_mul]
    have h2 : star cuntzS2Alg * (cuntzS2Alg * cuntzGenWord u *
        (star (cuntzGenWord v) * star cuntzS2Alg)) * cuntzS2Alg =
        cuntzGenWord u * star (cuntzGenWord v) := by
      simp only [mul_assoc, cuntzS2Alg_star_mul, mul_one]
      rw [← mul_assoc (star cuntzS2Alg) cuntzS2Alg, cuntzS2Alg_star_mul, one_mul]
    rw [h1, h2, smul_zero, zero_add]

private theorem isClosed_tendsto_pow_smul_one (T : CuntzAlg →L[ℂ] CuntzAlg)
    (ω : StrongDual ℂ CuntzAlg) (hTpow_norm : ∀ n : ℕ, ‖T ^ n‖ ≤ 1) :
    IsClosed
      {y : CuntzAlg | Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds (ω y • 1))} := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  change Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds (ω y • 1))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (3 * (1 + ‖ω‖))
  have hδ : 0 < δ := by
    have hden : 0 < 3 * (1 + ‖ω‖) := by linarith [norm_nonneg ω]
    exact div_pos hε hden
  rcases Metric.mem_closure_iff.mp hy δ hδ with ⟨x, hxR, hdist⟩
  rw [dist_eq_norm] at hdist
  rcases (Metric.tendsto_atTop.mp hxR) (ε / 3) (by linarith) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : (T ^ n) y - ω y • (1 : CuntzAlg) =
      (T ^ n) (y - x) + ((T ^ n) x - ω x • (1 : CuntzAlg)) +
        ω (x - y) • (1 : CuntzAlg) := by
    rw [map_sub, map_sub, sub_smul]
    abel
  have h1 : ‖(T ^ n) (y - x)‖ ≤ ‖y - x‖ := by
    calc ‖(T ^ n) (y - x)‖ ≤ ‖T ^ n‖ * ‖y - x‖ := (T ^ n).le_opNorm _
      _ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right (hTpow_norm n) (norm_nonneg _)
      _ = ‖y - x‖ := one_mul _
  have h2 : ‖(T ^ n) x - ω x • (1 : CuntzAlg)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hn
  have h3 : ‖ω (x - y) • (1 : CuntzAlg)‖ ≤ ‖ω‖ * ‖y - x‖ := by
    rw [norm_smul, norm_one, mul_one, ← neg_sub y x, map_neg, norm_neg]
    exact ω.le_opNorm (y - x)
  have h13 : (1 + ‖ω‖) * ‖y - x‖ < ε / 3 := by
    have hpos : 0 < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    have hmul := mul_lt_mul_of_pos_left hdist hpos
    have heq : (1 + ‖ω‖) * δ = ε / 3 := by
      dsimp only [δ]
      field_simp [ne_of_gt hpos]
    linarith
  calc ‖(T ^ n) y - ω y • (1 : CuntzAlg)‖
      = ‖(T ^ n) (y - x) + ((T ^ n) x - ω x • (1 : CuntzAlg)) +
          ω (x - y) • (1 : CuntzAlg)‖ := by rw [hsplit]
    _ ≤ ‖(T ^ n) (y - x) + ((T ^ n) x - ω x • (1 : CuntzAlg))‖ +
          ‖ω (x - y) • (1 : CuntzAlg)‖ := norm_add_le _ _
    _ ≤ ‖(T ^ n) (y - x)‖ + ‖(T ^ n) x - ω x • (1 : CuntzAlg)‖ +
          ‖ω (x - y) • (1 : CuntzAlg)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖y - x‖ + ‖(T ^ n) x - ω x • (1 : CuntzAlg)‖ + ‖ω‖ * ‖y - x‖ := by linarith
    _ = (1 + ‖ω‖) * ‖y - x‖ + ‖(T ^ n) x - ω x • (1 : CuntzAlg)‖ := by ring
    _ < ε / 3 + ε / 3 := by linarith
    _ < ε := by linarith

private theorem ergodic_of_tendsto_pow_smul_one (T : CuntzAlg →L[ℂ] CuntzAlg)
    (ω : StrongDual ℂ CuntzAlg)
    (hrelax : ∀ y : CuntzAlg,
      Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds (ω y • (1 : CuntzAlg))))
    (φ : StrongDual ℂ CuntzAlg) (hφ1 : φ 1 = 1) (hφT : ∀ y : CuntzAlg, φ (T y) = φ y) :
    φ = ω := by
  have hφpow : ∀ (n : ℕ) (y : CuntzAlg), φ ((T ^ n) y) = φ y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      change φ ((T ^ k) (T y)) = φ y
      rw [ih, hφT]
  apply ContinuousLinearMap.ext
  intro y
  have h1 : Filter.Tendsto (fun n : ℕ ↦ φ ((T ^ n) y)) Filter.atTop
      (nhds (φ (ω y • (1 : CuntzAlg)))) := (φ.continuous.tendsto _).comp (hrelax y)
  have h2 : (fun n : ℕ ↦ φ ((T ^ n) y)) = fun _ ↦ φ y := funext fun n ↦ hφpow n y
  rw [h2, map_smul, smul_eq_mul, hφ1, mul_one] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- For every weight pair `p₁ + p₂ = 1`, `T := cuntzTransfer cuntzSignAut p₁ p₂` preserves the
faithful Hermitian KMS state `ω` (`ω (T y) = ω y`) and relaxes every element `y : CuntzAlg` in norm
to its KMS expectation value `ω y • 1` (`(T ^ n) y → ω y • 1` as `n → ∞`). -/
theorem exists_cuntzTransfer_kms_relaxation {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp_sum : p₁ + p₂ = 1) :
    ∃ ω : StrongDual ℂ CuntzAlg,
      ω 1 = 1 ∧
      ω (cuntzS1Alg * star cuntzS1Alg) = (p₁ : ℂ) ∧
      ω (cuntzS2Alg * star cuntzS2Alg) = (p₂ : ℂ) ∧
      IsHermitianFunctional (B := cuntzModel) ω ∧
      IsFaithfulState (B := cuntzModel) ω ∧
      (∀ y : CuntzAlg, ω (cuntzTransfer cuntzSignAut p₁ p₂ y) = ω y) ∧
      (∀ y : CuntzAlg,
        Filter.Tendsto (fun n : ℕ ↦ ((cuntzTransfer cuntzSignAut p₁ p₂) ^ n) y)
          Filter.atTop (nhds (ω y • (1 : CuntzAlg)))) ∧
      (∀ φ : StrongDual ℂ CuntzAlg, φ 1 = 1 →
        (∀ y : CuntzAlg, φ (cuntzTransfer cuntzSignAut p₁ p₂ y) = φ y) → φ = ω) := by
  obtain ⟨K⟩ := mkCuntzKmsData hp₁ hp₂ hp_sum
  let T : CuntzAlg →L[ℂ] CuntzAlg := cuntzTransfer cuntzSignAut p₁ p₂
  have hT_sign : ∀ y : CuntzAlg,
      T y = (p₁ : ℂ) • (star cuntzS1Alg * y * cuntzS1Alg) +
        (p₂ : ℂ) • (star cuntzS2Alg * y * cuntzS2Alg) := cuntzTransfer_signAut p₁ p₂
  have hch := cuntzTransfer_quantum_channel cuntzSignAut hp₁ hp₂ hp_sum
  have hT1 : T 1 = 1 := hch.1
  have hTstar : ∀ y : CuntzAlg, T (star y) = star (T y) := hch.2.1
  have hTnorm : ‖T‖ = 1 := hch.2.2.1
  have hTpow_norm : ∀ n : ℕ, ‖T ^ n‖ ≤ 1 := fun n ↦ by
    induction n with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ]
      calc ‖T ^ k * T‖ ≤ ‖T ^ k‖ * ‖T‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by rw [hTnorm]; exact mul_le_mul_of_nonneg_right ih zero_le_one
        _ = 1 := one_mul 1
  have hTpow_star : ∀ (n : ℕ) (y : CuntzAlg), (T ^ n) (star y) = star ((T ^ n) y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      change (T ^ k) (T (star y)) = star ((T ^ k) (T y))
      rw [hTstar, ih]
  have hTpow_one : ∀ n : ℕ, (T ^ n) 1 = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      change (T ^ k) (T 1) = 1
      rw [hT1, ih]
  have hωT : ∀ y : CuntzAlg, K.ω (T y) = K.ω y := fun y ↦ by
    have h1 : (p₁ : ℂ) * K.ω (star cuntzS1Alg * y * cuntzS1Alg) =
        K.ω (cuntzS1Alg * star cuntzS1Alg * y) := by
      have hk := (K.hkms cuntzS1Alg K.hs1S).2 (star cuntzS1Alg * y)
      rw [K.hσs1, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc] at hk
      exact hk.symm
    have h2 : (p₂ : ℂ) * K.ω (star cuntzS2Alg * y * cuntzS2Alg) =
        K.ω (cuntzS2Alg * star cuntzS2Alg * y) := by
      have hk := (K.hkms cuntzS2Alg K.hs2S).2 (star cuntzS2Alg * y)
      rw [K.hσs2, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc] at hk
      exact hk.symm
    rw [hT_sign, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2, ← map_add,
      ← add_mul, cuntzAlg_range_add, one_mul]
  have hωTpow : ∀ (n : ℕ) (y : CuntzAlg), K.ω ((T ^ n) y) = K.ω y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      change K.ω ((T ^ k) (T y)) = K.ω y
      rw [ih, hωT]
  let r : ℝ := max p₁ p₂
  have hr_nonneg : 0 ≤ r := le_max_of_le_left (le_of_lt hp₁)
  have hr_lt1 : r < 1 := max_lt (by linarith) (by linarith)
  have hT_word_step : ∀ (a : Bool) (u : List Bool),
      T (cuntzGenWord (a :: u)) =
        (if a then (p₂ : ℂ) else (p₁ : ℂ)) • cuntzGenWord (u ++ [a]) := fun a u ↦ by
    cases a
    · rw [hT_sign, cuntzGenWord, cuntzGenWord_append]
      have h1 : star cuntzS1Alg * (cuntzS1Alg * cuntzGenWord u) * cuntzS1Alg =
          cuntzGenWord u * cuntzGenWord [false] := by
        simp only [cuntzGenWord, mul_one, ← mul_assoc, cuntzS1Alg_star_mul, one_mul]
      have h2 : star cuntzS2Alg * (cuntzS1Alg * cuntzGenWord u) * cuntzS2Alg = 0 := by
        simp only [← mul_assoc, cuntzS2Alg_star_mul_S1, zero_mul]
      rw [h1, h2, smul_zero, add_zero]
      rfl
    · rw [hT_sign, cuntzGenWord, cuntzGenWord_append]
      have h1 : star cuntzS1Alg * (cuntzS2Alg * cuntzGenWord u) * cuntzS1Alg = 0 := by
        simp only [← mul_assoc, cuntzS1Alg_star_mul_S2, zero_mul]
      have h2 : star cuntzS2Alg * (cuntzS2Alg * cuntzGenWord u) * cuntzS2Alg =
          cuntzGenWord u * cuntzGenWord [true] := by
        simp only [cuntzGenWord, mul_one, ← mul_assoc, cuntzS2Alg_star_mul, one_mul]
      rw [h1, h2, smul_zero, zero_add]
      rfl
  have hTpow_word_norm : ∀ (n : ℕ) (u : List Bool),
      u ≠ [] → ‖(T ^ n) (cuntzGenWord u)‖ ≤ r ^ n := by
    intro n
    induction n with
    | zero =>
      intro u _
      simpa using cuntzGenWord_norm_le_one u
    | succ k ih =>
      intro u hu
      cases u with
      | nil => exact (hu rfl).elim
      | cons a u' =>
        change ‖(T ^ k) (T (cuntzGenWord (a :: u')))‖ ≤ r ^ (k + 1)
        rw [hT_word_step, map_smul, norm_smul, pow_succ']
        have hne : u' ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil u' (List.cons_ne_nil a [])
        have hcoeff : ‖(if a then (p₂ : ℂ) else (p₁ : ℂ))‖ ≤ r := by
          cases a
          · simp only [Bool.false_eq_true, ↓reduceIte, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hp₁)]
            exact le_max_left p₁ p₂
          · simp only [↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp₂)]
            exact le_max_right p₁ p₂
        exact mul_le_mul hcoeff (ih (u' ++ [a]) hne) (norm_nonneg _) hr_nonneg
  have hω_eq_zero_of_tendsto_zero : ∀ y : CuntzAlg,
      Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds 0) → K.ω y = 0 := fun y hy ↦ by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ K.ω ((T ^ n) y)) Filter.atTop (nhds (K.ω 0)) :=
      (K.ω.continuous.tendsto 0).comp hy
    have h2 : (fun n : ℕ ↦ K.ω ((T ^ n) y)) = fun _ ↦ K.ω y := funext fun n ↦ hωTpow n y
    rw [h2, map_zero] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hword_zero : ∀ u : List Bool, u ≠ [] →
      Filter.Tendsto (fun n : ℕ ↦ (T ^ n) (cuntzGenWord u)) Filter.atTop (nhds 0) := fun u hu ↦ by
    refine squeeze_zero_norm (fun n ↦ hTpow_word_norm n u hu) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
  have hmonom_tendsto : ∀ u v : List Bool,
      Filter.Tendsto (fun n : ℕ ↦ (T ^ n) (cuntzGenWord u * star (cuntzGenWord v)))
        Filter.atTop (nhds (K.ω (cuntzGenWord u * star (cuntzGenWord v)) • (1 : CuntzAlg))) := by
    intro u
    induction u with
    | nil =>
      intro v
      cases v with
      | nil =>
        have h1 : cuntzGenWord [] * star (cuntzGenWord []) = 1 := by simp [cuntzGenWord]
        rw [h1, K.hω1, one_smul]
        simp [hTpow_one]
      | cons b v' =>
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (T ^ n) (star (cuntzGenWord (b :: v'))))
            Filter.atTop (nhds 0) := by
          have hst : (fun n : ℕ ↦ (T ^ n) (star (cuntzGenWord (b :: v')))) =
              fun n ↦ star ((T ^ n) (cuntzGenWord (b :: v'))) := funext fun n ↦ hTpow_star n _
          rw [hst]
          have hcomp := (continuous_star.tendsto (0 : CuntzAlg)).comp
            (hword_zero (b :: v') (List.cons_ne_nil b v'))
          rw [star_zero] at hcomp
          exact hcomp
        have hmul1 : cuntzGenWord [] * star (cuntzGenWord (b :: v')) =
            star (cuntzGenWord (b :: v')) := by simp [cuntzGenWord]
        rw [hmul1, hω_eq_zero_of_tendsto_zero _ h0, zero_smul]
        exact h0
    | cons a u' ih =>
      intro v
      cases v with
      | nil =>
        have hmul1 : cuntzGenWord (a :: u') * star (cuntzGenWord []) =
            cuntzGenWord (a :: u') := by simp [cuntzGenWord]
        have h0 := hword_zero (a :: u') (List.cons_ne_nil a u')
        rw [hmul1, hω_eq_zero_of_tendsto_zero _ h0, zero_smul]
        exact h0
      | cons b v' =>
        have hstep := cuntzTransfer_signAut_monom_step p₁ p₂ a b u' v'
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte] at hstep
          rw [← Filter.tendsto_add_atTop_iff_nat 1]
          let c : ℂ := if a then (p₂ : ℂ) else (p₁ : ℂ)
          have hω_step : K.ω (cuntzGenWord (a :: u') * star (cuntzGenWord (a :: v'))) =
              c * K.ω (cuntzGenWord u' * star (cuntzGenWord v')) := by
            rw [← hωT]
            change K.ω (cuntzTransfer cuntzSignAut p₁ p₂
              (cuntzGenWord (a :: u') * star (cuntzGenWord (a :: v')))) = _
            rw [hstep, map_smul, smul_eq_mul]
          rw [hω_step, mul_smul]
          have hshift : (fun n : ℕ ↦ (T ^ (n + 1))
              (cuntzGenWord (a :: u') * star (cuntzGenWord (a :: v')))) =
              fun n ↦ c • (T ^ n) (cuntzGenWord u' * star (cuntzGenWord v')) :=
            funext fun n ↦ by
              change (T ^ n) (cuntzTransfer cuntzSignAut p₁ p₂
                (cuntzGenWord (a :: u') * star (cuntzGenWord (a :: v')))) = _
              rw [hstep, map_smul]
          rw [hshift]
          exact (ih v').const_smul c
        · simp only [hab, ↓reduceIte] at hstep
          rw [← Filter.tendsto_add_atTop_iff_nat 1]
          have hω0 : K.ω (cuntzGenWord (a :: u') * star (cuntzGenWord (b :: v'))) = 0 := by
            rw [← hωT]
            change K.ω (cuntzTransfer cuntzSignAut p₁ p₂
              (cuntzGenWord (a :: u') * star (cuntzGenWord (b :: v')))) = 0
            rw [hstep, map_zero]
          rw [hω0, zero_smul]
          have hshift : (fun n : ℕ ↦ (T ^ (n + 1))
              (cuntzGenWord (a :: u') * star (cuntzGenWord (b :: v')))) = fun _ ↦ 0 :=
            funext fun n ↦ by
              change (T ^ n) (cuntzTransfer cuntzSignAut p₁ p₂
                (cuntzGenWord (a :: u') * star (cuntzGenWord (b :: v')))) = 0
              rw [hstep, map_zero]
          rw [hshift]
          exact tendsto_const_nhds
  let R : Submodule ℂ CuntzAlg :=
    { carrier := {y | Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds (K.ω y • 1))}
      zero_mem' := by
        change Filter.Tendsto (fun n : ℕ ↦ (T ^ n) 0) Filter.atTop (nhds (K.ω 0 • 1))
        simp
      add_mem' := fun {a b} ha hb ↦ by
        change Filter.Tendsto (fun n : ℕ ↦ (T ^ n) (a + b)) Filter.atTop
          (nhds (K.ω (a + b) • 1))
        simp_rw [map_add, add_smul]
        exact ha.add hb
      smul_mem' := fun c {a} ha ↦ by
        change Filter.Tendsto (fun n : ℕ ↦ (T ^ n) (c • a)) Filter.atTop
          (nhds (K.ω (c • a) • 1))
        simp_rw [map_smul, smul_eq_mul, mul_smul]
        exact ha.const_smul c }
  let M : Submodule ℂ CuntzAlg :=
    Submodule.span ℂ {x : CuntzAlg | ∃ u v : List Bool, x = cuntzGenWord u * star (cuntzGenWord v)}
  have hM_le_R : (M : Set CuntzAlg) ⊆ (R : Set CuntzAlg) := by
    intro y hy
    change y ∈ R
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ R) ?_ R.zero_mem
      (fun _ _ _ _ ha hb ↦ R.add_mem ha hb) (fun c _ _ ha ↦ R.smul_mem c ha) hy
    rintro x ⟨u, v, rfl⟩
    exact hmonom_tendsto u v
  have hR_closed : IsClosed (R : Set CuntzAlg) :=
    isClosed_tendsto_pow_smul_one T K.ω hTpow_norm
  have hR_all : ∀ y : CuntzAlg, y ∈ R := fun y ↦ by
    have hy_cl : y ∈ closure (M : Set CuntzAlg) := by
      change y ∈ M.topologicalClosure
      rw [cuntzGenWord_span_dense]
      trivial
    exact closure_minimal hM_le_R hR_closed hy_cl
  exact ⟨K.ω, K.hω1, K.hωs1, K.hωs2, K.hω_herm, K.hω_faith, hωT, hR_all,
    fun φ hφ1 hφT ↦ ergodic_of_tendsto_pow_smul_one T K.ω hR_all φ hφ1 hφT⟩

/-- On `cuntzModel`, the abstract `cuntzShift`-amplification
`(leftMulCLM (cuntzShift P)).comp (rightMulCLM (star (cuntzShift P)))` from
`twoSidedSubordSemigroup_internal_amp_positive` equals the `2 × 2` matrix-unit amplification
`∑_{i,j ∈ {1,2}} sᵢ * T (sᵢ* * x * sⱼ) * sⱼ*` inside `CuntzAlg`. -/
theorem twoSidedSubordSemigroup_cuntzShift_amp_eq
    (S : cuntzModel.Alg →L[ℂ] cuntzModel.Alg) {A : cuntzModel.Alg}
    (hL1 : ‖(leftMulCLM (B := cuntzModel) (holoEvol (B := cuntzModel) (-S A))).comp
      (leftMulCLM (B := cuntzModel) A)‖ < 1) (x : CuntzAlg) :
    let P : CuntzAlg := levySubordSemigroup (B := cuntzModel)
      (leftMulCLM (B := cuntzModel) (holoEvol (B := cuntzModel) (S A)))
      (leftMulCLM (B := cuntzModel) A) 1
    let T : CuntzAlg →L[ℂ] CuntzAlg := twoSidedSubordSemigroup (B := cuntzModel) S A
    ((leftMulCLM (B := cuntzModel) (cuntzShift P)).comp
      (rightMulCLM (B := cuntzModel) (star (cuntzShift P)))) x =
      cuntzS1Alg * T (star cuntzS1Alg * x * cuntzS1Alg) * star cuntzS1Alg +
        cuntzS1Alg * T (star cuntzS1Alg * x * cuntzS2Alg) * star cuntzS2Alg +
        cuntzS2Alg * T (star cuntzS2Alg * x * cuntzS1Alg) * star cuntzS1Alg +
        cuntzS2Alg * T (star cuntzS2Alg * x * cuntzS2Alg) * star cuntzS2Alg := by
  have hcoinc := levySubordSemigroup_schrodinger_heisenberg_coincide (B := cuntzModel) S hL1
  dsimp only
  let P : CuntzAlg := levySubordSemigroup (B := cuntzModel)
    (leftMulCLM (B := cuntzModel) (holoEvol (B := cuntzModel) (S A)))
    (leftMulCLM (B := cuntzModel) A) 1
  let T : CuntzAlg →L[ℂ] CuntzAlg := twoSidedSubordSemigroup (B := cuntzModel) S A
  have hTx : ∀ y : CuntzAlg, T y = P * y * star P := fun y ↦ by
    have h := congrArg (fun F : cuntzModel.Alg →L[ℂ] cuntzModel.Alg ↦ F y) hcoinc
    change T y = P * (y * star P) at h
    rwa [← mul_assoc] at h
  change cuntzShift P * (x * star (cuntzShift P)) =
    cuntzS1Alg * T (star cuntzS1Alg * x * cuntzS1Alg) * star cuntzS1Alg +
      cuntzS1Alg * T (star cuntzS1Alg * x * cuntzS2Alg) * star cuntzS2Alg +
      cuntzS2Alg * T (star cuntzS2Alg * x * cuntzS1Alg) * star cuntzS1Alg +
      cuntzS2Alg * T (star cuntzS2Alg * x * cuntzS2Alg) * star cuntzS2Alg
  rw [hTx, hTx, hTx, hTx]
  change (cuntzS1Alg * P * star cuntzS1Alg + cuntzS2Alg * P * star cuntzS2Alg) *
      (x * star (cuntzS1Alg * P * star cuntzS1Alg + cuntzS2Alg * P * star cuntzS2Alg)) = _
  rw [star_add, star_mul, star_mul, star_star, star_mul, star_mul, star_star,
    mul_add, add_mul, mul_add, mul_add]
  simp only [mul_assoc, add_assoc]

/-- The `2 × 2` `cuntzShift`-amplification of `twoSidedSubordSemigroup S A` is an internal
Stinespring corner (`stinespringOp`). -/
theorem twoSidedSubordSemigroup_cuntzShift_amp_cp
    (S : cuntzModel.Alg →L[ℂ] cuntzModel.Alg) (A : cuntzModel.Alg) :
    let P : CuntzAlg := levySubordSemigroup (B := cuntzModel)
      (leftMulCLM (B := cuntzModel) (holoEvol (B := cuntzModel) (S A)))
      (leftMulCLM (B := cuntzModel) A) 1
    ∃ (K : cuntzModel.Alg) (α : cuntzModel.Alg →⋆ₐ[ℂ] cuntzModel.Alg),
      ((leftMulCLM (B := cuntzModel) (cuntzShift P)).comp
        (rightMulCLM (B := cuntzModel) (star (cuntzShift P)))) =
        stinespringOp (B := cuntzModel) K α :=
  stinespring_conj_right (B := cuntzModel) _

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
  have hgenC' := cuntzAlg_gen_closed
  obtain ⟨Φ, _, _, _⟩ := existsUnique_cuntz_starAlgEquiv h1 h2 hsum hgenB'
    cuntzS1Alg_star_mul cuntzS2Alg_star_mul cuntzAlg_range_add hgenC'
  exact ⟨Φ⟩

/-- Dynamical mixing, relaxation to KMS equilibrium, and ergodicity (uniqueness of the invariant
state) for any arbitrary `B : BoundedSystem`, transported from `exists_cuntzTransfer_kms_relaxation`
across `iso_cuntzModel B`. -/
theorem exists_boundedSystem_kms_relaxation_ergodic (B : BoundedSystem.{u}) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp_sum : p₁ + p₂ = 1) :
    ∃ (T : B.Alg →L[ℂ] B.Alg) (ω : StrongDual ℂ B.Alg),
      T 1 = 1 ∧
      IsStarPreserving T ∧
      ‖T‖ = 1 ∧
      ¬ IsMultiplicativeMap T ∧
      ω 1 = 1 ∧
      IsHermitianFunctional ω ∧
      IsFaithfulState ω ∧
      (∀ y : B.Alg, ω (T y) = ω y) ∧
      (∀ y : B.Alg,
        Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds (ω y • (1 : B.Alg)))) ∧
      (∀ φ : StrongDual ℂ B.Alg, φ 1 = 1 → (∀ y : B.Alg, φ (T y) = φ y) → φ = ω) := by
  obtain ⟨Ψ⟩ := iso_cuntzModel B
  rcases exists_cuntzTransfer_kms_relaxation hp₁ hp₂ hp_sum with
    ⟨ω₀, hω₀1, _, _, hω₀_herm, hω₀_faith, hω₀T, hrelax₀, hergodic₀⟩
  have hch₀ := cuntzTransfer_quantum_channel cuntzSignAut hp₁ hp₂ hp_sum
  let T₀ : CuntzAlg →L[ℂ] CuntzAlg := cuntzTransfer cuntzSignAut p₁ p₂
  let U : B.Alg →L[ℂ] CuntzAlg :=
    Ψ.toStarAlgHom.toLinearMap.mkContinuous 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le Ψ.toStarAlgHom.toNonUnitalStarAlgHom x
  let Uinv : CuntzAlg →L[ℂ] B.Alg :=
    Ψ.symm.toStarAlgHom.toLinearMap.mkContinuous 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le Ψ.symm.toStarAlgHom.toNonUnitalStarAlgHom x
  have hU_le : ∀ x : B.Alg, ‖U x‖ ≤ ‖x‖ := fun x ↦
    NonUnitalStarAlgHom.norm_apply_le Ψ.toStarAlgHom.toNonUnitalStarAlgHom x
  have hUinv_le : ∀ x : CuntzAlg, ‖Uinv x‖ ≤ ‖x‖ := fun x ↦
    NonUnitalStarAlgHom.norm_apply_le Ψ.symm.toStarAlgHom.toNonUnitalStarAlgHom x
  let T : B.Alg →L[ℂ] B.Alg := Uinv.comp (T₀.comp U)
  let ω : StrongDual ℂ B.Alg := ω₀.comp U
  have hT_pow : ∀ (n : ℕ) (y : B.Alg), (T ^ n) y = Uinv ((T₀ ^ n) (U y)) := by
    intro n
    induction n with
    | zero => intro y; exact (Ψ.symm_apply_apply y).symm
    | succ k ih =>
      intro y
      change (T ^ k) (Uinv (T₀ (U y))) = Uinv ((T₀ ^ k) (T₀ (U y)))
      rw [ih]
      congr 1
      have hUUinv : U (Uinv (T₀ (U y))) = T₀ (U y) := Ψ.apply_symm_apply _
      rw [hUUinv]
  have hT1 : T 1 = 1 := by
    change Ψ.symm (T₀ (Ψ 1)) = 1
    rw [map_one, hch₀.1, map_one]
  have hTstar : IsStarPreserving T := fun y ↦ by
    change Ψ.symm (T₀ (Ψ (star y))) = star (Ψ.symm (T₀ (Ψ y)))
    have hst : T₀ (star (Ψ y)) = star (T₀ (Ψ y)) := hch₀.2.1 (Ψ y)
    rw [map_star, hst, map_star]
  have hTnorm : ‖T‖ = 1 := by
    have hle : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun y ↦ ?_
      rw [one_mul]
      change ‖Uinv (T₀ (U y))‖ ≤ ‖y‖
      calc ‖Uinv (T₀ (U y))‖ ≤ ‖T₀ (U y)‖ := hUinv_le _
        _ ≤ ‖T₀‖ * ‖U y‖ := T₀.le_opNorm _
        _ = ‖U y‖ := by rw [hch₀.2.2.1, one_mul]
        _ ≤ ‖y‖ := hU_le y
    have hge : 1 ≤ ‖T‖ := by
      have h := T.le_opNorm (1 : B.Alg)
      rw [hT1, norm_one, mul_one] at h
      exact h
    exact le_antisymm hle hge
  have hTnot_mul : ¬ IsMultiplicativeMap T := by
    intro hmul
    apply hch₀.2.2.2.2
    intro (a : CuntzAlg)
    apply ContinuousLinearMap.ext
    intro (b : CuntzAlg)
    change T₀ (a * b) = T₀ a * T₀ b
    have h := congrArg (fun F : B.Alg →L[ℂ] B.Alg ↦ Ψ (F (Ψ.symm b))) (hmul (Ψ.symm a))
    change Ψ (Ψ.symm (T₀ (Ψ (Ψ.symm a * Ψ.symm b)))) =
      Ψ (Ψ.symm (T₀ (Ψ (Ψ.symm a))) * Ψ.symm (T₀ (Ψ (Ψ.symm b)))) at h
    rw [Ψ.apply_symm_apply, map_mul Ψ, map_mul Ψ, Ψ.apply_symm_apply, Ψ.apply_symm_apply,
      Ψ.apply_symm_apply, Ψ.apply_symm_apply] at h
    exact h
  have hω1 : ω 1 = 1 := by
    change ω₀ (Ψ 1) = 1
    rw [map_one, hω₀1]
  have hω_herm : IsHermitianFunctional ω := fun y ↦ by
    change ω₀ (Ψ (star y)) = star (ω₀ (Ψ y))
    rw [map_star]
    exact hω₀_herm (Ψ y)
  have hω_faith : IsFaithfulState ω := fun y hy h0 ↦ by
    have hΨy : (0 : CuntzAlg) ≤ Ψ y := by
      rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy with ⟨z, rfl⟩
      rw [map_mul, map_star]
      exact star_mul_self_nonneg (Ψ z)
    have hz0 : Ψ y = 0 := hω₀_faith (Ψ y) hΨy h0
    simpa [map_zero] using congrArg Ψ.symm hz0
  have hωT : ∀ y : B.Alg, ω (T y) = ω y := fun y ↦ by
    change ω₀ (Ψ (Ψ.symm (T₀ (Ψ y)))) = ω₀ (Ψ y)
    rw [Ψ.apply_symm_apply]
    exact hω₀T (Ψ y)
  have hrelax : ∀ y : B.Alg,
      Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds (ω y • (1 : B.Alg))) := fun y ↦ by
    have h1 := (Uinv.continuous.tendsto (ω₀ (U y) • (1 : CuntzAlg))).comp (hrelax₀ (U y))
    have heq : (fun n : ℕ ↦ (T ^ n) y) = Uinv ∘ fun n : ℕ ↦ (T₀ ^ n) (U y) :=
      funext fun n ↦ hT_pow n y
    rw [heq]
    have hlim : Uinv (ω₀ (U y) • (1 : CuntzAlg)) = ω y • (1 : B.Alg) := by
      rw [map_smul]
      change ω y • Ψ.symm 1 = ω y • (1 : B.Alg)
      rw [map_one]
    rwa [hlim] at h1
  have hergodic : ∀ φ : StrongDual ℂ B.Alg, φ 1 = 1 →
      (∀ y : B.Alg, φ (T y) = φ y) → φ = ω := fun φ hφ1 hφT ↦ by
    let φ₀ : StrongDual ℂ CuntzAlg := φ.comp Uinv
    have hφ₀1 : φ₀ 1 = 1 := by change φ (Ψ.symm 1) = 1; rw [map_one, hφ1]
    have hφ₀T : ∀ y : CuntzAlg, φ₀ (T₀ y) = φ₀ y := fun y ↦ by
      have h := hφT (Ψ.symm y)
      change φ (Ψ.symm (T₀ (Ψ (Ψ.symm y)))) = φ (Ψ.symm y) at h
      change φ (Ψ.symm (T₀ y)) = φ (Ψ.symm y)
      rwa [Ψ.apply_symm_apply] at h
    have hφ₀_eq : φ₀ = ω₀ := hergodic₀ φ₀ hφ₀1 hφ₀T
    apply ContinuousLinearMap.ext
    intro y
    have h := congrArg (fun f : StrongDual ℂ CuntzAlg ↦ f (U y)) hφ₀_eq
    change φ (Ψ.symm (Ψ y)) = ω y at h
    simpa [Ψ.symm_apply_apply] using h
  exact ⟨T, ω, hT1, hTstar, hTnorm, hTnot_mul, hω1, hω_herm, hω_faith, hωT, hrelax, hergodic⟩

/-- Unitary KMS phase factor `p^{it} = exp(i · t · log p)` for `p > 0`. -/
noncomputable def kmsPhase (p t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((t * Real.log p : ℝ) : ℂ))

theorem kmsPhase_zero (p : ℝ) : kmsPhase p 0 = 1 := by
  simp [kmsPhase]

theorem kmsPhase_add (p t s : ℝ) :
    kmsPhase p (t + s) = kmsPhase p t * kmsPhase p s := by
  unfold kmsPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem kmsPhase_star_mul (p t : ℝ) : star (kmsPhase p t) * kmsPhase p t = 1 := by
  unfold kmsPhase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : starRingEnd ℂ (Complex.I * ((t * Real.log p : ℝ) : ℂ)) +
      Complex.I * ((t * Real.log p : ℝ) : ℂ) = 0 := by
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h0, Complex.exp_zero]

theorem kmsPhase_mul_star (p t : ℝ) : kmsPhase p t * star (kmsPhase p t) = 1 := by
  rw [mul_comm]
  exact kmsPhase_star_mul p t

/-- 1-parameter KMS modular `*-automorphism` group `σ_t` on `CuntzAlg`, sending `s₁ ↦ p₁^{it} • s₁`
and `s₂ ↦ p₂^{it} • s₂`. -/
noncomputable def cuntzKmsFlow (p₁ p₂ : ℝ) (t : ℝ) : CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg := by
  have hgen := cuntzAlg_gen_closed
  have h1 : star (kmsPhase p₁ t • cuntzS1Alg) * (kmsPhase p₁ t • cuntzS1Alg) = 1 := by
    rw [star_smul, smul_mul_smul_comm, kmsPhase_star_mul, cuntzS1Alg_star_mul, one_smul]
  have h2 : star (kmsPhase p₂ t • cuntzS2Alg) * (kmsPhase p₂ t • cuntzS2Alg) = 1 := by
    rw [star_smul, smul_mul_smul_comm, kmsPhase_star_mul, cuntzS2Alg_star_mul, one_smul]
  have hsum : (kmsPhase p₁ t • cuntzS1Alg) * star (kmsPhase p₁ t • cuntzS1Alg) +
      (kmsPhase p₂ t • cuntzS2Alg) * star (kmsPhase p₂ t • cuntzS2Alg) = 1 := by
    rw [star_smul, star_smul, smul_mul_smul_comm, smul_mul_smul_comm, kmsPhase_mul_star,
      kmsPhase_mul_star, one_smul, one_smul, cuntzAlg_range_add]
  have hgen' : ∀ S : StarSubalgebra ℂ CuntzAlg, IsClosed (S : Set CuntzAlg) →
      kmsPhase p₁ t • cuntzS1Alg ∈ S → kmsPhase p₂ t • cuntzS2Alg ∈ S →
      ∀ x : CuntzAlg, x ∈ S := by
    intro S hS ht1 ht2 x
    have hs1 : cuntzS1Alg ∈ S := by
      have h := S.smul_mem ht1 (star (kmsPhase p₁ t))
      rwa [smul_smul, kmsPhase_star_mul, one_smul] at h
    have hs2 : cuntzS2Alg ∈ S := by
      have h := S.smul_mem ht2 (star (kmsPhase p₂ t))
      rwa [smul_smul, kmsPhase_star_mul, one_smul] at h
    exact hgen S hS hs1 hs2 x
  exact Classical.choose (existsUnique_cuntz_starAlgEquiv cuntzS1Alg_star_mul cuntzS2Alg_star_mul
    cuntzAlg_range_add hgen h1 h2 hsum hgen')

private theorem cuntzKmsFlow_spec (p₁ p₂ t : ℝ) :
    cuntzKmsFlow p₁ p₂ t cuntzS1Alg = kmsPhase p₁ t • cuntzS1Alg ∧
    cuntzKmsFlow p₁ p₂ t cuntzS2Alg = kmsPhase p₂ t • cuntzS2Alg := by
  have hgen := cuntzAlg_gen_closed
  have h1 : star (kmsPhase p₁ t • cuntzS1Alg) * (kmsPhase p₁ t • cuntzS1Alg) = 1 := by
    rw [star_smul, smul_mul_smul_comm, kmsPhase_star_mul, cuntzS1Alg_star_mul, one_smul]
  have h2 : star (kmsPhase p₂ t • cuntzS2Alg) * (kmsPhase p₂ t • cuntzS2Alg) = 1 := by
    rw [star_smul, smul_mul_smul_comm, kmsPhase_star_mul, cuntzS2Alg_star_mul, one_smul]
  have hsum : (kmsPhase p₁ t • cuntzS1Alg) * star (kmsPhase p₁ t • cuntzS1Alg) +
      (kmsPhase p₂ t • cuntzS2Alg) * star (kmsPhase p₂ t • cuntzS2Alg) = 1 := by
    rw [star_smul, star_smul, smul_mul_smul_comm, smul_mul_smul_comm, kmsPhase_mul_star,
      kmsPhase_mul_star, one_smul, one_smul, cuntzAlg_range_add]
  have hgen' : ∀ S : StarSubalgebra ℂ CuntzAlg, IsClosed (S : Set CuntzAlg) →
      kmsPhase p₁ t • cuntzS1Alg ∈ S → kmsPhase p₂ t • cuntzS2Alg ∈ S →
      ∀ x : CuntzAlg, x ∈ S := by
    intro S hS ht1 ht2 x
    have hs1 : cuntzS1Alg ∈ S := by
      have h := S.smul_mem ht1 (star (kmsPhase p₁ t))
      rwa [smul_smul, kmsPhase_star_mul, one_smul] at h
    have hs2 : cuntzS2Alg ∈ S := by
      have h := S.smul_mem ht2 (star (kmsPhase p₂ t))
      rwa [smul_smul, kmsPhase_star_mul, one_smul] at h
    exact hgen S hS hs1 hs2 x
  have hspec := Classical.choose_spec (existsUnique_cuntz_starAlgEquiv cuntzS1Alg_star_mul
    cuntzS2Alg_star_mul cuntzAlg_range_add hgen h1 h2 hsum hgen')
  exact ⟨hspec.1, hspec.2.1⟩

private theorem cuntzAlg_starAlgEquiv_eq_of_gens (Φ Ψ : CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg)
    (h1 : Φ cuntzS1Alg = Ψ cuntzS1Alg) (h2 : Φ cuntzS2Alg = Ψ cuntzS2Alg) :
    Φ = Ψ := by
  have hgen := cuntzAlg_gen_closed
  let eqSub : StarSubalgebra ℂ CuntzAlg :=
    { carrier := { x : CuntzAlg | Φ x = Ψ x }
      mul_mem' := fun ha hb ↦ by
        change Φ (_ * _) = Ψ (_ * _)
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by change Φ 1 = Ψ 1; rw [map_one, map_one]
      add_mem' := fun ha hb ↦ by
        change Φ (_ + _) = Ψ (_ + _)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by change Φ 0 = Ψ 0; rw [map_zero, map_zero]
      algebraMap_mem' := fun r ↦ by
        change Φ (algebraMap ℂ CuntzAlg r) = Ψ (algebraMap ℂ CuntzAlg r)
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_one]
      star_mem' := fun ha ↦ by
        change Φ (star _) = Ψ (star _)
        rw [map_star, map_star, ha] }
  have hcontΦ : Continuous (Φ : CuntzAlg → CuntzAlg) :=
    (starAlgHomCLM (B := cuntzModel) Φ.toStarAlgHom).continuous
  have hcontΨ : Continuous (Ψ : CuntzAlg → CuntzAlg) :=
    (starAlgHomCLM (B := cuntzModel) Ψ.toStarAlgHom).continuous
  have hclosed : IsClosed (eqSub : Set CuntzAlg) := isClosed_eq hcontΦ hcontΨ
  apply StarAlgEquiv.ext
  intro x
  exact hgen eqSub hclosed h1 h2 x

theorem cuntzKmsFlow_zero (p₁ p₂ : ℝ) :
    cuntzKmsFlow p₁ p₂ 0 = StarAlgEquiv.refl ℂ CuntzAlg := by
  apply cuntzAlg_starAlgEquiv_eq_of_gens
  · rw [(cuntzKmsFlow_spec p₁ p₂ 0).1, kmsPhase_zero, one_smul]; rfl
  · rw [(cuntzKmsFlow_spec p₁ p₂ 0).2, kmsPhase_zero, one_smul]; rfl

theorem cuntzKmsFlow_add (p₁ p₂ t s : ℝ) :
    (cuntzKmsFlow p₁ p₂ t).trans (cuntzKmsFlow p₁ p₂ s) = cuntzKmsFlow p₁ p₂ (t + s) := by
  apply cuntzAlg_starAlgEquiv_eq_of_gens
  · change cuntzKmsFlow p₁ p₂ s (cuntzKmsFlow p₁ p₂ t cuntzS1Alg) = _
    rw [(cuntzKmsFlow_spec p₁ p₂ t).1, map_smul, (cuntzKmsFlow_spec p₁ p₂ s).1,
      (cuntzKmsFlow_spec p₁ p₂ (t + s)).1, smul_smul, kmsPhase_add]
  · change cuntzKmsFlow p₁ p₂ s (cuntzKmsFlow p₁ p₂ t cuntzS2Alg) = _
    rw [(cuntzKmsFlow_spec p₁ p₂ t).2, map_smul, (cuntzKmsFlow_spec p₁ p₂ s).2,
      (cuntzKmsFlow_spec p₁ p₂ (t + s)).2, smul_smul, kmsPhase_add]

theorem cuntzKmsFlow_comm_cuntzTransfer (p₁ p₂ t : ℝ) (y : CuntzAlg) :
    cuntzTransfer cuntzSignAut p₁ p₂ (cuntzKmsFlow p₁ p₂ t y) =
      cuntzKmsFlow p₁ p₂ t (cuntzTransfer cuntzSignAut p₁ p₂ y) := by
  rw [cuntzTransfer_signAut, cuntzTransfer_signAut, map_add, map_smul, map_smul, map_mul,
    map_mul, map_mul, map_mul, map_star, map_star, (cuntzKmsFlow_spec p₁ p₂ t).1,
    (cuntzKmsFlow_spec p₁ p₂ t).2, star_smul, star_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (kmsPhase p₁ t) (star (kmsPhase p₁ t)),
    mul_comm (kmsPhase p₂ t) (star (kmsPhase p₂ t)),
    kmsPhase_star_mul, kmsPhase_star_mul, mul_one, mul_one]

theorem cuntzKmsFlow_continuous (p₁ p₂ : ℝ) (y : CuntzAlg) :
    Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t y) := by
  have hgen := cuntzAlg_gen_closed
  let contSub : StarSubalgebra ℂ CuntzAlg :=
    { carrier := { x : CuntzAlg | Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t x) }
      mul_mem' := fun ha hb ↦ by
        change Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t (_ * _))
        simp only [map_mul]
        exact Continuous.mul ha hb
      one_mem' := by
        change Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t 1)
        simpa only [map_one] using continuous_const
      add_mem' := fun ha hb ↦ by
        change Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t (_ + _))
        simp only [map_add]
        exact Continuous.add ha hb
      zero_mem' := by
        change Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t 0)
        simpa only [map_zero] using continuous_const
      algebraMap_mem' := fun r ↦ by
        change Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t (algebraMap ℂ CuntzAlg r))
        simpa only [Algebra.algebraMap_eq_smul_one, map_smul, map_one] using continuous_const
      star_mem' := fun ha ↦ by
        change Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t (star _))
        simp only [map_star]
        exact Continuous.star ha }
  have hclosed : IsClosed (contSub : Set CuntzAlg) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    change Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t z)
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    rcases Metric.mem_closure_iff.mp hz (ε / 3) (by linarith) with ⟨x, hx, hzx⟩
    rcases Metric.continuous_iff.mp hx t₀ (ε / 3) (by linarith) with ⟨δ, hδ, hδx⟩
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hnorm : ∀ s : ℝ, ‖cuntzKmsFlow p₁ p₂ s (z - x)‖ ≤ ‖z - x‖ := fun s ↦
      NonUnitalStarAlgHom.norm_apply_le
        (cuntzKmsFlow p₁ p₂ s).toStarAlgHom.toNonUnitalStarAlgHom (z - x)
    have h1 : ‖cuntzKmsFlow p₁ p₂ t z - cuntzKmsFlow p₁ p₂ t x‖ < ε / 3 := by
      rw [← map_sub]
      calc ‖cuntzKmsFlow p₁ p₂ t (z - x)‖ ≤ ‖z - x‖ := hnorm t
        _ = dist z x := (dist_eq_norm z x).symm
        _ < ε / 3 := hzx
    have h2 : ‖cuntzKmsFlow p₁ p₂ t x - cuntzKmsFlow p₁ p₂ t₀ x‖ < ε / 3 := by
      rw [← dist_eq_norm]
      exact hδx t ht
    have h3 : ‖cuntzKmsFlow p₁ p₂ t₀ x - cuntzKmsFlow p₁ p₂ t₀ z‖ < ε / 3 := by
      rw [norm_sub_rev, ← map_sub]
      calc ‖cuntzKmsFlow p₁ p₂ t₀ (z - x)‖ ≤ ‖z - x‖ := hnorm t₀
        _ = dist z x := (dist_eq_norm z x).symm
        _ < ε / 3 := hzx
    rw [dist_eq_norm]
    calc ‖cuntzKmsFlow p₁ p₂ t z - cuntzKmsFlow p₁ p₂ t₀ z‖
        = ‖(cuntzKmsFlow p₁ p₂ t z - cuntzKmsFlow p₁ p₂ t x) +
            ((cuntzKmsFlow p₁ p₂ t x - cuntzKmsFlow p₁ p₂ t₀ x) +
              (cuntzKmsFlow p₁ p₂ t₀ x - cuntzKmsFlow p₁ p₂ t₀ z))‖ := by abel_nf
      _ ≤ ‖cuntzKmsFlow p₁ p₂ t z - cuntzKmsFlow p₁ p₂ t x‖ +
            ‖(cuntzKmsFlow p₁ p₂ t x - cuntzKmsFlow p₁ p₂ t₀ x) +
              (cuntzKmsFlow p₁ p₂ t₀ x - cuntzKmsFlow p₁ p₂ t₀ z)‖ := norm_add_le _ _
      _ ≤ ‖cuntzKmsFlow p₁ p₂ t z - cuntzKmsFlow p₁ p₂ t x‖ +
            (‖cuntzKmsFlow p₁ p₂ t x - cuntzKmsFlow p₁ p₂ t₀ x‖ +
              ‖cuntzKmsFlow p₁ p₂ t₀ x - cuntzKmsFlow p₁ p₂ t₀ z‖) := by
          gcongr; exact norm_add_le _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  have hph_cont : ∀ p : ℝ, Continuous (fun t : ℝ ↦ kmsPhase p t) := fun p ↦ by
    unfold kmsPhase
    fun_prop
  have hs1 : cuntzS1Alg ∈ contSub := by
    change Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t cuntzS1Alg)
    have heq : (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t cuntzS1Alg) =
        (fun t : ℝ ↦ kmsPhase p₁ t • cuntzS1Alg) := funext fun t ↦ (cuntzKmsFlow_spec p₁ p₂ t).1
    rw [heq]
    exact (hph_cont p₁).smul continuous_const
  have hs2 : cuntzS2Alg ∈ contSub := by
    change Continuous (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t cuntzS2Alg)
    have heq : (fun t : ℝ ↦ cuntzKmsFlow p₁ p₂ t cuntzS2Alg) =
        (fun t : ℝ ↦ kmsPhase p₂ t • cuntzS2Alg) := funext fun t ↦ (cuntzKmsFlow_spec p₁ p₂ t).2
    rw [heq]
    exact (hph_cont p₂).smul continuous_const
  exact hgen contSub hclosed hs1 hs2 y

theorem cuntzKmsFlow_nontrivial {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp_sum : p₁ + p₂ = 1) :
    ∃ t : ℝ, cuntzKmsFlow p₁ p₂ t ≠ StarAlgEquiv.refl ℂ CuntzAlg := by
  have hp₁_lt : p₁ < 1 := by linarith
  have hlog : Real.log p₁ ≠ 0 := ne_of_lt (Real.log_neg hp₁ hp₁_lt)
  refine ⟨Real.pi / Real.log p₁, fun h ↦ ?_⟩
  have hs1 := congrArg (fun F : CuntzAlg ≃⋆ₐ[ℂ] CuntzAlg ↦ F cuntzS1Alg) h
  change cuntzKmsFlow p₁ p₂ (Real.pi / Real.log p₁) cuntzS1Alg = cuntzS1Alg at hs1
  rw [(cuntzKmsFlow_spec p₁ p₂ (Real.pi / Real.log p₁)).1] at hs1
  have hph : kmsPhase p₁ (Real.pi / Real.log p₁) = -1 := by
    unfold kmsPhase
    rw [div_mul_cancel₀ _ hlog]
    simpa [mul_comm] using Complex.exp_pi_mul_I
  rw [hph, neg_one_smul] at hs1
  have h2 : (2 : ℂ) • cuntzS1Alg = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hs1.symm
  have h0 : cuntzS1Alg = 0 := by
    have h3 := congrArg (((2 : ℂ)⁻¹) • ·) h2
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at h3
  have h10 : (1 : CuntzAlg) = 0 := by rw [← cuntzS1Alg_star_mul, h0, mul_zero]
  exact one_ne_zero h10

private theorem cuntzTransfer_signAut_kadisonSchwarz {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp_sum : p₁ + p₂ = 1) :
    IsKadisonSchwarz (B := cuntzModel) (cuntzTransfer cuntzSignAut p₁ p₂) := by
  intro (z : CuntzAlg)
  let T : CuntzAlg →L[ℂ] CuntzAlg := cuntzTransfer cuntzSignAut p₁ p₂
  let K₁ : CuntzAlg := ((Real.sqrt p₁ : ℝ) : ℂ) • cuntzS1Alg
  let K₂ : CuntzAlg := ((Real.sqrt p₂ : ℝ) : ℂ) • cuntzS2Alg
  have hsqrt1 : ((Real.sqrt p₁ : ℝ) : ℂ) * ((Real.sqrt p₁ : ℝ) : ℂ) = (p₁ : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hp₁.le
  have hsqrt2 : ((Real.sqrt p₂ : ℝ) : ℂ) * ((Real.sqrt p₂ : ℝ) : ℂ) = (p₂ : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hp₂.le
  have hT_eq : ∀ y : CuntzAlg, T y = star K₁ * y * K₁ + star K₂ * y * K₂ := fun y ↦ by
    change cuntzTransfer cuntzSignAut p₁ p₂ y = _
    rw [cuntzTransfer_signAut]
    dsimp only [K₁, K₂]
    rw [star_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hsqrt1, hsqrt2]
  have hKsum : star K₁ * K₁ + star K₂ * K₂ = 1 := by
    have h := hT_eq 1
    rw [mul_one, mul_one] at h
    have h1 : T 1 = 1 := by
      change cuntzTransfer cuntzSignAut p₁ p₂ 1 = 1
      rw [cuntzTransfer_signAut, mul_one, mul_one, cuntzS1Alg_star_mul, cuntzS2Alg_star_mul,
        ← add_smul]
      have hs : (p₁ : ℂ) + (p₂ : ℂ) = 1 := by exact_mod_cast hp_sum
      change ((p₁ : ℂ) + (p₂ : ℂ)) • (1 : CuntzAlg) = 1
      rw [hs, one_smul]
    exact h.symm.trans h1
  have hstarT : star (T z) = T (star z) := by
    rw [hT_eq z, hT_eq (star z), star_add, star_mul, star_mul, star_mul, star_mul,
      star_star, star_star]
    simp only [mul_assoc]
  have hdiff : T (star z * z) - T (star z) * T z =
      star (z * K₁ - K₁ * T z) * (z * K₁ - K₁ * T z) +
      star (z * K₂ - K₂ * T z) * (z * K₂ - K₂ * T z) := by
    rw [star_sub, star_sub, star_mul, star_mul, star_mul, star_mul,
      sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, hT_eq (star z * z)]
    have h1 : star K₁ * (star z * z) * K₁ = star K₁ * star z * (z * K₁) := by
      simp only [mul_assoc]
    have h2 : star K₂ * (star z * z) * K₂ = star K₂ * star z * (z * K₂) := by
      simp only [mul_assoc]
    have h3 : (star K₁ * star z * (K₁ * T z) + star K₂ * star z * (K₂ * T z)) =
        T (star z) * T z := by
      rw [hT_eq (star z), add_mul]
      simp only [mul_assoc]
    have h4 : (star (T z) * star K₁ * (z * K₁) + star (T z) * star K₂ * (z * K₂)) =
        T (star z) * T z := by
      rw [hstarT, hT_eq z, mul_add]
      simp only [mul_assoc]
    have h5 : (star (T z) * star K₁ * (K₁ * T z) + star (T z) * star K₂ * (K₂ * T z)) =
        T (star z) * T z := by
      rw [hstarT]
      calc T (star z) * star K₁ * (K₁ * T z) + T (star z) * star K₂ * (K₂ * T z)
          = T (star z) * (star K₁ * K₁ + star K₂ * K₂) * T z := by
            simp only [mul_add, add_mul, mul_assoc]
        _ = T (star z) * T z := by rw [hKsum, mul_one]
    rw [h1, h2]
    have hrearr :
        (star K₁ * star z * (z * K₁) - star K₁ * star z * (K₁ * T z) -
          (star (T z) * star K₁ * (z * K₁) - star (T z) * star K₁ * (K₁ * T z))) +
        (star K₂ * star z * (z * K₂) - star K₂ * star z * (K₂ * T z) -
          (star (T z) * star K₂ * (z * K₂) - star (T z) * star K₂ * (K₂ * T z))) =
        (star K₁ * star z * (z * K₁) + star K₂ * star z * (z * K₂)) -
        (star K₁ * star z * (K₁ * T z) + star K₂ * star z * (K₂ * T z)) -
        (star (T z) * star K₁ * (z * K₁) + star (T z) * star K₂ * (z * K₂)) +
        (star (T z) * star K₁ * (K₁ * T z) + star (T z) * star K₂ * (K₂ * T z)) := by abel
    rw [hrearr, h3, h4, h5]
    abel
  apply sub_nonneg.mp
  change (0 : CuntzAlg) ≤ T (star z * z) - T (star z) * T z
  rw [hdiff]
  exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

private theorem genCarreDuChamp_sub_one_ge {B : BoundedSystem.{u}} {T : B.Alg →L[ℂ] B.Alg}
    (hTstar : IsStarPreserving T) (hTKS : IsKadisonSchwarz T) (z : B.Alg) :
    star (z - T z) * (z - T z) ≤ genCarreDuChamp (T - 1) z := by
  have hdiff : genCarreDuChamp (T - 1) z - star (z - T z) * (z - T z) =
      T (star z * z) - T (star z) * T z := by
    unfold genCarreDuChamp
    change (T (star z * z) - star z * z) - star z * (T z - z) - (T (star z) - star z) * z -
        star (z - T z) * (z - T z) = T (star z * z) - T (star z) * T z
    rw [star_sub, ← hTstar z]
    simp only [sub_mul, mul_sub]
    abel
  apply sub_nonneg.mp
  rw [hdiff]
  exact sub_nonneg.mpr (hTKS z)

private theorem clm_pow_succ_apply {B : BoundedSystem.{u}} (A : B.Alg →L[ℂ] B.Alg)
    (n : ℕ) (x : B.Alg) :
    (A ^ (n + 1)) x = A ((A ^ n) x) := by
  rw [pow_succ']
  rfl

private theorem clm_opNorm_pow_le {B : BoundedSystem.{u}} (A : B.Alg →L[ℂ] B.Alg) (n : ℕ) :
    ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ', pow_succ']
    calc ‖A * A ^ n‖ = ‖A.comp (A ^ n)‖ := rfl
      _ ≤ ‖A‖ * ‖A ^ n‖ := A.opNorm_comp_le (A ^ n)
      _ ≤ ‖A‖ * ‖A‖ ^ n := mul_le_mul_of_nonneg_left ih (norm_nonneg A)

private theorem clm_expSeries_hasSum {B : BoundedSystem.{u}} (A : B.Alg →L[ℂ] B.Alg) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • A ^ n) (NormedSpace.exp A) := by
  simpa [NormedSpace.expSeries_apply_eq] using
    NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A

private theorem real_expSeries_hasSum (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private theorem clm_exp_add_of_commute {B : BoundedSystem.{u}} {A C : B.Alg →L[ℂ] B.Alg}
    (h : Commute A C) :
    NormedSpace.exp (A + C) = NormedSpace.exp A * NormedSpace.exp C := by
  let : Module ℚ (B.Alg →L[ℂ] B.Alg) := Module.compHom _ (algebraMap ℚ ℝ)
  let : IsScalarTower ℚ ℝ (B.Alg →L[ℂ] B.Alg) :=
    ⟨fun q r f ↦ by
      change (algebraMap ℚ ℝ q * r) • f = algebraMap ℚ ℝ q • (r • f)
      rw [mul_smul]⟩
  let : NormedAlgebra ℚ (B.Alg →L[ℂ] B.Alg) :=
    NormedAlgebra.restrictScalars ℚ ℝ (B.Alg →L[ℂ] B.Alg)
  exact NormedSpace.exp_add_of_commute h

private theorem clm_norm_exp_le {B : BoundedSystem.{u}} (A : B.Alg →L[ℂ] B.Alg) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hser := clm_expSeries_hasSum A
  have hexp : HasSum (fun n : ℕ ↦ ‖A‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖A‖) :=
    real_expSeries_hasSum ‖A‖
  have hle : ∀ n : ℕ, ‖(n.factorial : ℝ)⁻¹ • A ^ n‖ ≤ ‖A‖ ^ n / (n.factorial : ℝ) := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (clm_opNorm_pow_le A n) (by positivity)
  have hsumm : Summable (fun n : ℕ ↦ ‖(n.factorial : ℝ)⁻¹ • A ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hexp.summable
  calc ‖NormedSpace.exp A‖
      = ‖∑' n : ℕ, (n.factorial : ℝ)⁻¹ • A ^ n‖ := by rw [hser.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(n.factorial : ℝ)⁻¹ • A ^ n‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' n : ℕ, ‖A‖ ^ n / (n.factorial : ℝ) :=
        Summable.tsum_le_tsum hle hsumm hexp.summable
    _ = Real.exp ‖A‖ := hexp.tsum_eq

private theorem real_smul_eq_complex_smul {B : BoundedSystem.{u}} (r : ℝ) (x : B.Alg) :
    r • x = (r : ℂ) • x := by
  rw [← algebraMap_smul ℂ r x]
  rfl

private theorem real_smul_star {B : BoundedSystem.{u}} (r : ℝ) (x : B.Alg) :
    star (r • x) = r • star x := by
  rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, star_smul, Complex.star_def,
    Complex.conj_ofReal]

private theorem exp_sub_one_eq_smul_exp {B : BoundedSystem.{u}} (T : B.Alg →L[ℂ] B.Alg) (s : ℝ) :
    NormedSpace.exp (s • (T - 1)) = Real.exp (-s) • NormedSpace.exp (s • T) := by
  have hcomm : Commute (s • T) ((-s) • (1 : B.Alg →L[ℂ] B.Alg)) := by
    simp [Commute, SemiconjBy]
  have hsum : s • (T - (1 : B.Alg →L[ℂ] B.Alg)) = s • T + (-s) • (1 : B.Alg →L[ℂ] B.Alg) := by
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  rw [hsum, clm_exp_add_of_commute hcomm]
  have hexp1 : NormedSpace.exp ((-s) • (1 : B.Alg →L[ℂ] B.Alg)) =
      Real.exp (-s) • (1 : B.Alg →L[ℂ] B.Alg) := by
    have h1 := clm_expSeries_hasSum ((-s) • (1 : B.Alg →L[ℂ] B.Alg))
    have h2 := (real_expSeries_hasSum (-s)).smul_const (1 : B.Alg →L[ℂ] B.Alg)
    have heq : (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((-s) • (1 : B.Alg →L[ℂ] B.Alg)) ^ n) =
        (fun n : ℕ ↦ ((-s) ^ n / (n.factorial : ℝ)) • (1 : B.Alg →L[ℂ] B.Alg)) := by
      ext n
      rw [smul_pow, one_pow, smul_smul, div_eq_inv_mul]
    rw [heq] at h1
    exact h1.unique h2
  rw [hexp1, mul_smul_comm, mul_one]

private theorem continuous_rg_semigroup_tendsto {B : BoundedSystem.{u}}
    (T : B.Alg →L[ℂ] B.Alg) (ω : StrongDual ℂ B.Alg)
    (hTnorm : ‖T‖ ≤ 1)
    (hrelax : ∀ y : B.Alg,
      Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds (ω y • (1 : B.Alg))))
    (y : B.Alg) :
    Filter.Tendsto (fun s : ℝ ↦ NormedSpace.exp (s • (T - 1)) y) Filter.atTop
      (nhds (ω y • (1 : B.Alg))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hrel := Metric.tendsto_atTop.mp (hrelax y) (ε / 2) (by linarith)
  rcases hrel with ⟨N, hN⟩
  let M : ℝ := (∑ n ∈ Finset.range N, ‖(T ^ n) y - ω y • (1 : B.Alg)‖) + 1
  have hMpos : 0 < M := by
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N, ‖(T ^ n) y - ω y • (1 : B.Alg)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hpoly_zero : Filter.Tendsto
      (fun s : ℝ ↦ Real.exp (-s) * ∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ))
      Filter.atTop (nhds 0) := by
    have hterm : ∀ n : ℕ,
        Filter.Tendsto (fun s : ℝ ↦ Real.exp (-s) * (s ^ n / (n.factorial : ℝ)))
          Filter.atTop (nhds 0) := fun n ↦ by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
      have h2 := h1.div_const (n.factorial : ℝ)
      have heq : (fun s : ℝ ↦ Real.exp (-s) * (s ^ n / (n.factorial : ℝ))) =
          (fun s : ℝ ↦ s ^ n * Real.exp (-s) / (n.factorial : ℝ)) := by
        ext s; ring
      rw [heq]
      simpa [zero_div] using h2
    have hsum : ∀ k : ℕ, Filter.Tendsto
        (fun s : ℝ ↦ ∑ n ∈ Finset.range k, Real.exp (-s) * (s ^ n / (n.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hadd := ih.add (hterm k)
        simpa [Finset.sum_range_succ] using hadd
    simpa [Finset.mul_sum] using hsum N
  rcases (Metric.tendsto_atTop.mp hpoly_zero (ε / (2 * M)) (by positivity)) with ⟨S₀, hS₀⟩
  refine ⟨max S₀ 0, fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := le_trans (le_max_right _ _) hs
  have hsS : S₀ ≤ s := le_trans (le_max_left _ _) hs
  have hexp_ser : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • T) ^ n) y)
      (NormedSpace.exp (s • T) y) :=
    (clm_expSeries_hasSum (s • T)).map (ContinuousLinearMap.apply ℂ B.Alg y)
      (ContinuousLinearMap.apply ℂ B.Alg y).continuous
  have hexp_real : HasSum (fun n : ℕ ↦ s ^ n / (n.factorial : ℝ)) (Real.exp s) :=
    real_expSeries_hasSum s
  have hexp_const : HasSum (fun n : ℕ ↦ (s ^ n / (n.factorial : ℝ)) • (ω y • (1 : B.Alg)))
      (Real.exp s • (ω y • (1 : B.Alg))) :=
    hexp_real.smul_const (ω y • (1 : B.Alg))
  have hterm_eq : ∀ n : ℕ, ((n.factorial : ℝ)⁻¹ • (s • T) ^ n) y =
      (s ^ n / (n.factorial : ℝ)) • (T ^ n) y := fun n ↦ by
    rw [smul_pow]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_smul, div_eq_inv_mul]
  have hdiff_sum : HasSum
      (fun n : ℕ ↦ (s ^ n / (n.factorial : ℝ)) • ((T ^ n) y - ω y • (1 : B.Alg)))
      (NormedSpace.exp (s • T) y - Real.exp s • (ω y • (1 : B.Alg))) := by
    have h1 : HasSum (fun n : ℕ ↦ (s ^ n / (n.factorial : ℝ)) • (T ^ n) y)
        (NormedSpace.exp (s • T) y) := by
      simpa only [hterm_eq] using hexp_ser
    simpa only [smul_sub] using h1.sub hexp_const
  have hPdiff : NormedSpace.exp (s • (T - 1)) y - ω y • (1 : B.Alg) =
      Real.exp (-s) • (NormedSpace.exp (s • T) y - Real.exp s • (ω y • (1 : B.Alg))) := by
    rw [exp_sub_one_eq_smul_exp, FunLike.coe_smul, Pi.smul_apply, smul_sub, smul_smul,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hsumm_w : Summable
      (fun n : ℕ ↦ (s ^ n / (n.factorial : ℝ)) * ‖(T ^ n) y - ω y • (1 : B.Alg)‖) := by
    have hpow : ∀ n : ℕ, ‖(T ^ n) y - ω y • (1 : B.Alg)‖ ≤ ‖y‖ + ‖ω y • (1 : B.Alg)‖ :=
      fun n ↦ by
        calc ‖(T ^ n) y - ω y • (1 : B.Alg)‖
            ≤ ‖(T ^ n) y‖ + ‖ω y • (1 : B.Alg)‖ := norm_sub_le _ _
          _ ≤ ‖T ^ n‖ * ‖y‖ + ‖ω y • (1 : B.Alg)‖ := by gcongr; exact (T ^ n).le_opNorm y
          _ ≤ 1 * ‖y‖ + ‖ω y • (1 : B.Alg)‖ := by
              gcongr
              calc ‖T ^ n‖ ≤ ‖T‖ ^ n := clm_opNorm_pow_le T n
                _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg T) hTnorm n
                _ = 1 := one_pow n
          _ = ‖y‖ + ‖ω y • (1 : B.Alg)‖ := by rw [one_mul]
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (hpow n) (by positivity))
      (hexp_real.summable.mul_right _)
  have hnorm_sum : ‖NormedSpace.exp (s • T) y - Real.exp s • (ω y • (1 : B.Alg))‖ ≤
      ∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) * ‖(T ^ n) y - ω y • (1 : B.Alg)‖ := by
    have hbd : ∀ n : ℕ,
        ‖(s ^ n / (n.factorial : ℝ)) • ((T ^ n) y - ω y • (1 : B.Alg))‖ =
          (s ^ n / (n.factorial : ℝ)) * ‖(T ^ n) y - ω y • (1 : B.Alg)‖ := fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsumm_n : Summable
        (fun n : ℕ ↦ ‖(s ^ n / (n.factorial : ℝ)) • ((T ^ n) y - ω y • (1 : B.Alg))‖) := by
      simpa only [hbd] using hsumm_w
    calc ‖NormedSpace.exp (s • T) y - Real.exp s • (ω y • (1 : B.Alg))‖
        = ‖∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) • ((T ^ n) y - ω y • (1 : B.Alg))‖ := by
          rw [hdiff_sum.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖(s ^ n / (n.factorial : ℝ)) • ((T ^ n) y - ω y • (1 : B.Alg))‖ :=
          norm_tsum_le_tsum_norm hsumm_n
      _ = ∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) * ‖(T ^ n) y - ω y • (1 : B.Alg)‖ := by
          simp_rw [hbd]
  rw [dist_eq_norm, hPdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsplit := hsumm_w.sum_add_tsum_nat_add N
  have hhead : ∑ n ∈ Finset.range N,
      (s ^ n / (n.factorial : ℝ)) * ‖(T ^ n) y - ω y • (1 : B.Alg)‖ ≤
      M * ∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hle : ‖(T ^ n) y - ω y • (1 : B.Alg)‖ ≤ M := by
      have h1 : ‖(T ^ n) y - ω y • (1 : B.Alg)‖ ≤
          ∑ k ∈ Finset.range N, ‖(T ^ k) y - ω y • (1 : B.Alg)‖ :=
        Finset.single_le_sum (f := fun k ↦ ‖(T ^ k) y - ω y • (1 : B.Alg)‖)
          (fun _ _ ↦ norm_nonneg _) hn
      linarith
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have htail : ∑' k : ℕ,
      (s ^ (k + N) / ((k + N).factorial : ℝ)) * ‖(T ^ (k + N)) y - ω y • (1 : B.Alg)‖ ≤
      (ε / 2) * Real.exp s := by
    have hle : ∀ k : ℕ,
        (s ^ (k + N) / ((k + N).factorial : ℝ)) * ‖(T ^ (k + N)) y - ω y • (1 : B.Alg)‖ ≤
        (s ^ (k + N) / ((k + N).factorial : ℝ)) * (ε / 2) := fun k ↦ by
      have hk := hN (k + N) (Nat.le_add_left N k)
      rw [dist_eq_norm] at hk
      exact mul_le_mul_of_nonneg_left hk.le (by positivity)
    have h1 := Summable.tsum_le_tsum hle
      (hsumm_w.comp_injective (add_left_injective N))
      ((hexp_real.summable.comp_injective (add_left_injective N)).mul_right (ε / 2))
    rw [tsum_mul_right] at h1
    have h2 : ∑' k : ℕ, s ^ (k + N) / ((k + N).factorial : ℝ) ≤ Real.exp s := by
      have hs2 := hexp_real.summable.sum_add_tsum_nat_add N
      rw [hexp_real.tsum_eq] at hs2
      have hpos : 0 ≤ ∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    calc ∑' k : ℕ,
          (s ^ (k + N) / ((k + N).factorial : ℝ)) * ‖(T ^ (k + N)) y - ω y • (1 : B.Alg)‖
        ≤ (∑' k : ℕ, s ^ (k + N) / ((k + N).factorial : ℝ)) * (ε / 2) := h1
      _ ≤ Real.exp s * (ε / 2) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = (ε / 2) * Real.exp s := mul_comm _ _
  have hpoly_lt : Real.exp (-s) * ∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ) <
      ε / (2 * M) := by
    have h := hS₀ s hsS
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h
    · exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hhead_lt : Real.exp (-s) * (M * ∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ)) <
      ε / 2 := by
    have h1 : Real.exp (-s) * (M * ∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ)) =
        M * (Real.exp (-s) * ∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ)) := by ring
    rw [h1]
    calc M * (Real.exp (-s) * ∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ))
        < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hpoly_lt hMpos
      _ = ε / 2 := by field_simp [ne_of_gt hMpos]
  calc Real.exp (-s) * ‖NormedSpace.exp (s • T) y - Real.exp s • (ω y • (1 : B.Alg))‖
      ≤ Real.exp (-s) *
          (∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) * ‖(T ^ n) y - ω y • (1 : B.Alg)‖) :=
        mul_le_mul_of_nonneg_left hnorm_sum (Real.exp_pos _).le
    _ = Real.exp (-s) *
          ((∑ n ∈ Finset.range N,
              (s ^ n / (n.factorial : ℝ)) * ‖(T ^ n) y - ω y • (1 : B.Alg)‖) +
            ∑' k : ℕ,
              (s ^ (k + N) / ((k + N).factorial : ℝ)) *
                ‖(T ^ (k + N)) y - ω y • (1 : B.Alg)‖) := by rw [← hsplit]
    _ ≤ Real.exp (-s) *
          (M * (∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ)) + (ε / 2) * Real.exp s) := by
        gcongr
    _ = Real.exp (-s) * (M * ∑ n ∈ Finset.range N, s ^ n / (n.factorial : ℝ)) + ε / 2 := by
        rw [mul_add]
        have hcan : Real.exp (-s) * ((ε / 2) * Real.exp s) = ε / 2 := by
          rw [← mul_assoc, mul_comm (Real.exp (-s)), mul_assoc, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, mul_one]
        rw [hcan]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private theorem continuous_rg_h_theorem {B : BoundedSystem.{u}}
    (T : B.Alg →L[ℂ] B.Alg) (ω : StrongDual ℂ B.Alg)
    (hTstar : IsStarPreserving T) (hTKS : IsKadisonSchwarz T)
    (hωT : ∀ y : B.Alg, ω (T y) = ω y)
    (hωpos : ∀ a : B.Alg, (0 : B.Alg) ≤ a → 0 ≤ (ω a).re)
    (hω_faith : IsFaithfulState ω)
    (hω_im : ∀ a : B.Alg, (0 : B.Alg) ≤ a → (ω a).im = 0)
    (hrelax : ∀ y : B.Alg,
      Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds (ω y • (1 : B.Alg)))) :
    let L : B.Alg →L[ℂ] B.Alg := T - 1
    let P : ℝ → B.Alg →L[ℂ] B.Alg := fun s ↦ NormedSpace.exp (s • L)
    (∀ (s : ℝ) (y : B.Alg),
      HasDerivAt (fun u : ℝ ↦ (ω (star (P u y) * P u y)).re)
        (-(ω (genCarreDuChamp L (P s y))).re) s) ∧
    (∀ z : B.Alg, 0 ≤ (ω (genCarreDuChamp L z)).re) ∧
    (∀ z : B.Alg, (ω (genCarreDuChamp L z)).re = 0 → z = ω z • (1 : B.Alg)) ∧
    (∀ y : B.Alg, Antitone (fun s : ℝ ↦ (ω (star (P s y) * P s y)).re)) := by
  intro L P
  have hLstar : IsStarPreserving L := fun z ↦ by
    change T (star z) - star z = star (T z - z)
    rw [star_sub, hTstar]
  have hωL : ∀ z : B.Alg, ω (L z) = 0 := fun z ↦ by
    change ω (T z - z) = 0
    rw [map_sub, hωT, sub_self]
  have hPstar : ∀ (s : ℝ) (z : B.Alg), P s (star z) = star (P s z) := fun s z ↦ by
    have hpow : ∀ n : ℕ, ((s • L) ^ n) (star z) = star (((s • L) ^ n) z) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [clm_pow_succ_apply (s • L) n (star z), clm_pow_succ_apply (s • L) n z, ih]
        simp only [FunLike.coe_smul, Pi.smul_apply, real_smul_star]
        rw [hLstar]
    have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • L) ^ n) (star z))
        (P s (star z)) :=
      (clm_expSeries_hasSum (s • L)).map (ContinuousLinearMap.apply ℂ B.Alg (star z))
        (ContinuousLinearMap.apply ℂ B.Alg (star z)).continuous
    have h2 : HasSum (fun n : ℕ ↦ star (((n.factorial : ℝ)⁻¹ • (s • L) ^ n) z))
        (star (P s z)) :=
      ((clm_expSeries_hasSum (s • L)).map (ContinuousLinearMap.apply ℂ B.Alg z)
        (ContinuousLinearMap.apply ℂ B.Alg z).continuous).map
        (starAddEquiv : B.Alg ≃+ B.Alg) continuous_star
    have heq : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • L) ^ n) (star z)) =
        (fun n : ℕ ↦ star (((n.factorial : ℝ)⁻¹ • (s • L) ^ n) z)) := by
      ext n
      simp only [FunLike.coe_smul, Pi.smul_apply, hpow, real_smul_star]
    rw [heq] at h1
    exact h1.unique h2
  have hPderiv : ∀ (s : ℝ) (y : B.Alg),
      HasDerivAt (fun u : ℝ ↦ P u y) (L (P s y)) s := fun s y ↦ by
    have h1 := hasDerivAt_exp_smul_const L s
    have hcomm : P s * L = L * P s :=
      ((Commute.refl L).smul_left s).exp_left
    rw [hcomm] at h1
    have hev :=
      ((ContinuousLinearMap.apply ℂ B.Alg y).restrictScalars ℝ).hasFDerivAt (x := P s)
    exact hev.comp_hasDerivAt s h1
  have hderiv_re : ∀ (s : ℝ) (y : B.Alg),
      HasDerivAt (fun u : ℝ ↦ (ω (star (P u y) * P u y)).re)
        (-(ω (genCarreDuChamp L (P s y))).re) s := fun s y ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ P u y) (L (P s y)) s := hPderiv s y
    have hd2 : HasDerivAt (fun u : ℝ ↦ star (P u y)) (L (star (P s y))) s := by
      have h := hPderiv s (star y)
      simpa only [hPstar] using h
    have hmul : HasDerivAt (fun u : ℝ ↦ star (P u y) * P u y)
        (L (star (P s y)) * P s y + star (P s y) * L (P s y)) s :=
      hd2.mul hd1
    have hωd := (ω.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hmul
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hωd
    have hval : (ω (L (star (P s y)) * P s y + star (P s y) * L (P s y))).re =
        -(ω (genCarreDuChamp L (P s y))).re := by
      have hid : L (star (P s y)) * P s y + star (P s y) * L (P s y) =
          L (star (P s y) * P s y) - genCarreDuChamp L (P s y) := by
        unfold genCarreDuChamp; abel
      rw [hid, map_sub, hωL, zero_sub, Complex.neg_re]
    simpa only [Function.comp_def, Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars',
      hval] using hre
  have hnonneg : ∀ z : B.Alg, 0 ≤ (ω (genCarreDuChamp L z)).re := fun z ↦
    hωpos _ (le_trans (star_mul_self_nonneg (z - T z)) (genCarreDuChamp_sub_one_ge hTstar hTKS z))
  have hstrict : ∀ z : B.Alg, (ω (genCarreDuChamp L z)).re = 0 → z = ω z • (1 : B.Alg) := by
    intro z hz0
    have hge := genCarreDuChamp_sub_one_ge hTstar hTKS z
    have h0le : (0 : B.Alg) ≤ genCarreDuChamp L z := le_trans (star_mul_self_nonneg _) hge
    have hω0 : ω (genCarreDuChamp L z) = 0 := Complex.ext hz0 (hω_im _ h0le)
    have hG0 : genCarreDuChamp L z = 0 := hω_faith _ h0le hω0
    have hsq0 : star (z - T z) * (z - T z) = 0 := by
      rw [hG0] at hge
      exact le_antisymm hge (star_mul_self_nonneg _)
    have hTz : T z = z := (sub_eq_zero.mp (star_mul_self_eq_zero.mp hsq0)).symm
    have hpow : ∀ n : ℕ, (T ^ n) z = z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [clm_pow_succ_apply, ih, hTz]
    have hconst : Filter.Tendsto (fun n : ℕ ↦ (T ^ n) z) Filter.atTop (nhds z) := by
      simp_rw [hpow]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst (hrelax z)
  have hanti : ∀ y : B.Alg, Antitone (fun s : ℝ ↦ (ω (star (P s y) * P s y)).re) := fun y ↦ by
    apply antitone_of_deriv_nonpos
    · exact fun s ↦ (hderiv_re s y).differentiableAt
    · intro s
      rw [(hderiv_re s y).deriv]
      linarith [hnonneg (P s y)]
  exact ⟨hderiv_re, hnonneg, hstrict, hanti⟩

private theorem clm_exp_stinespring_closure {B : BoundedSystem.{u}} (T : B.Alg →L[ℂ] B.Alg)
    {s : ℝ} (hs : 0 ≤ s)
    (hT_cp : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg), T = stinespringOp (B := B) K α) :
    ∀ ε : ℝ, 0 < ε → ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      ‖Real.exp (-s) • NormedSpace.exp (s • T) - stinespringOp (B := B) K α‖ < ε := by
  have h0_cp : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      (0 : B.Alg →L[ℂ] B.Alg) = stinespringOp (B := B) K α := by
    refine ⟨0, StarAlgHom.id ℂ B.Alg, ?_⟩
    ext x
    change (0 : B.Alg) = star (0 : B.Alg) * (x * 0)
    simp
  have h1_cp : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      (1 : B.Alg →L[ℂ] B.Alg) = stinespringOp (B := B) K α := by
    refine ⟨1, StarAlgHom.id ℂ B.Alg, ?_⟩
    ext x
    change x = star (1 : B.Alg) * (x * 1)
    rw [star_one, one_mul, mul_one]
  have hpow_cp : ∀ n : ℕ, ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      T ^ n = stinespringOp (B := B) K α := fun n ↦ by
    induction n with
    | zero => simpa only [pow_zero] using h1_cp
    | succ k ih =>
      rw [pow_succ]
      exact stinespring_comp (B := B) _ _ ih hT_cp
  have hterm_cp : ∀ n : ℕ, ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      ((n.factorial : ℝ)⁻¹ • (s • T) ^ n) = stinespringOp (B := B) K α := fun n ↦ by
    rw [smul_pow, smul_smul]
    have hcoef : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ * s ^ n := by positivity
    have heq : ((n.factorial : ℝ)⁻¹ * s ^ n) • (T ^ n) =
        (((n.factorial : ℝ)⁻¹ * s ^ n : ℝ) : ℂ) • (T ^ n) := by
      ext x; exact real_smul_eq_complex_smul _ _
    rw [heq]
    exact stinespring_smul (B := B) _ hcoef _ (hpow_cp n)
  have hsum_cp : ∀ F : Finset ℕ, ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
      (Real.exp (-s) • ∑ n ∈ F, ((n.factorial : ℝ)⁻¹ • (s • T) ^ n)) =
        stinespringOp (B := B) K α := by
    intro F
    have hF : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
        (∑ n ∈ F, ((n.factorial : ℝ)⁻¹ • (s • T) ^ n)) = stinespringOp (B := B) K α := by
      classical
      induction F using Finset.induction_on with
      | empty => simpa using h0_cp
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        exact stinespring_add (B := B) _ _ (hterm_cp a) ih
    have heq : Real.exp (-s) • (∑ n ∈ F, ((n.factorial : ℝ)⁻¹ • (s • T) ^ n)) =
        ((Real.exp (-s) : ℝ) : ℂ) • (∑ n ∈ F, ((n.factorial : ℝ)⁻¹ • (s • T) ^ n)) := by
      ext x; exact real_smul_eq_complex_smul _ _
    rw [heq]
    exact stinespring_smul (B := B) _ (Real.exp_pos (-s)).le _ hF
  intro ε hε
  have hhas : HasSum (fun n : ℕ ↦ Real.exp (-s) • ((n.factorial : ℝ)⁻¹ • (s • T) ^ n))
      (Real.exp (-s) • NormedSpace.exp (s • T)) :=
    (clm_expSeries_hasSum (s • T)).const_smul (Real.exp (-s))
  have htend := Metric.tendsto_nhds.mp hhas ε hε
  rcases Filter.Eventually.exists htend with ⟨F, hF⟩
  rcases hsum_cp F with ⟨K, α, hKα⟩
  refine ⟨K, α, ?_⟩
  rw [← hKα]
  rw [← Finset.smul_sum, dist_comm, dist_eq_norm] at hF
  exact hF

private theorem cuntzKmsFlow_analytic_kms {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp_sum : p₁ + p₂ = 1) (ω₀ : StrongDual ℂ CuntzAlg)
    (hergodic₀ : ∀ φ : StrongDual ℂ CuntzAlg, φ 1 = 1 →
      (∀ y : CuntzAlg, φ (cuntzTransfer cuntzSignAut p₁ p₂ y) = φ y) → φ = ω₀) :
    ∃ S₀ : StarSubalgebra ℂ CuntzAlg, Dense (S₀ : Set CuntzAlg) ∧
      ∀ b ∈ S₀, ∃ F : ℂ → CuntzAlg, Differentiable ℂ F ∧
        (∀ t : ℝ, F (t : ℂ) = cuntzKmsFlow p₁ p₂ t b) ∧
        (∀ a : CuntzAlg, ω₀ (b * a) = ω₀ (a * F (-Complex.I))) := by
  have hgen := cuntzAlg_gen_closed
  rcases exists_two_fold_kms_state cuntzS1Alg_star_mul cuntzS2Alg_star_mul cuntzAlg_range_add
    hgen hp₁ hp₂ hp_sum with
    ⟨ωp, σ_mod, _, hω1p, hωs1, hωs2, hωpT_raw, _, _, _, hs1S, hs2S, hs1starS, hs2starS, _,
      hσs1, hσs2, hσs1star, hσs2star, hkms, _, _, _, _⟩
  let φp : StrongDual ℂ CuntzAlg :=
    ωp.toLinearMap.mkContinuousOfExistsBound
      (by rcases ωp.exists_norm_apply_le with ⟨C, hC⟩; exact ⟨C, hC⟩)
  have hφp_eq : φp = ω₀ := by
    refine hergodic₀ φp hω1p fun x ↦ ?_
    have hT0x : cuntzTransfer cuntzSignAut p₁ p₂ x =
        (p₁ : ℂ) • (star cuntzS1Alg * x * cuntzS1Alg) +
          (p₂ : ℂ) • (star cuntzS2Alg * x * cuntzS2Alg) := by
      change (p₁ : ℂ) • (star (cuntzSignAut cuntzS1Alg) * x * cuntzSignAut cuntzS1Alg) +
        (p₂ : ℂ) • (star (cuntzSignAut cuntzS2Alg) * x * cuntzSignAut cuntzS2Alg) = _
      simp only [cuntzSignAut_apply_s1, cuntzSignAut_apply_s2, star_neg, neg_mul, mul_neg, neg_neg]
    change ωp (cuntzTransfer cuntzSignAut p₁ p₂ x) = ωp x
    rw [hT0x, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hωs1, ← hωs2]
    exact hωpT_raw x
  have hω₀_eq : ∀ x : CuntzAlg, ω₀ x = ωp x := fun x ↦ by
    rw [← hφp_eq]; rfl
  have hp1_ne : (p₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp₁)
  have hp2_ne : (p₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp₂)
  have hσ1 : σ_mod cuntzS1Alg = (p₁ : ℂ) • cuntzS1Alg := by rwa [hωs1] at hσs1
  have hσ2 : σ_mod cuntzS2Alg = (p₂ : ℂ) • cuntzS2Alg := by rwa [hωs2] at hσs2
  have hσ1s : σ_mod (star cuntzS1Alg) = (p₁ : ℂ)⁻¹ • star cuntzS1Alg := by
    rw [hωs1] at hσs1star
    have h := congrArg ((p₁ : ℂ)⁻¹ • ·) hσs1star
    rw [smul_smul, inv_mul_cancel₀ hp1_ne, one_smul] at h
    exact h
  have hσ2s : σ_mod (star cuntzS2Alg) = (p₂ : ℂ)⁻¹ • star cuntzS2Alg := by
    rw [hωs2] at hσs2star
    have h := congrArg ((p₂ : ℂ)⁻¹ • ·) hσs2star
    rw [smul_smul, inv_mul_cancel₀ hp2_ne, one_smul] at h
    exact h
  let G : Set CuntzAlg := {cuntzS1Alg, cuntzS2Alg, star cuntzS1Alg, star cuntzS2Alg}
  let A₀ : Subalgebra ℂ CuntzAlg := Algebra.adjoin ℂ G
  have hA₀_star : ∀ x ∈ A₀, star x ∈ A₀ := fun x hx ↦ by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl | rfl)
      · exact Algebra.subset_adjoin (by simp [G])
      · exact Algebra.subset_adjoin (by simp [G])
      · rw [star_star]; exact Algebra.subset_adjoin (by simp [G])
      · rw [star_star]; exact Algebra.subset_adjoin (by simp [G])
    · intro r
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
      exact A₀.algebraMap_mem _
    · intro x y _ _ hx' hy'
      rw [star_add]; exact A₀.add_mem hx' hy'
    · intro x y _ _ hx' hy'
      rw [star_mul]; exact A₀.mul_mem hy' hx'
  let S₀ : StarSubalgebra ℂ CuntzAlg := { A₀ with star_mem' := fun hx ↦ hA₀_star _ hx }
  have hS₀_dense : Dense (S₀ : Set CuntzAlg) := by
    rw [dense_iff_closure_eq]
    have htop : S₀.topologicalClosure = ⊤ := by
      have hle : StarAlgebra.adjoin ℂ ({cuntzS1Alg, cuntzS2Alg} : Set CuntzAlg) ≤ S₀ := by
        rw [StarAlgebra.adjoin_le_iff]
        rintro y (rfl | rfl)
        · exact Algebra.subset_adjoin (by simp [G])
        · exact Algebra.subset_adjoin (by simp [G])
      exact top_unique (cuntzAlg_topClosure_adjoin ▸ StarSubalgebra.topologicalClosure_mono hle)
    change (S₀.topologicalClosure : Set CuntzAlg) = Set.univ
    rw [htop]; rfl
  refine ⟨S₀, hS₀_dense, fun b hb ↦ ?_⟩
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
  · rintro y (rfl | rfl | rfl | rfl)
    · refine ⟨fun z ↦ Complex.exp (Complex.I * z * (Real.log p₁ : ℂ)) • cuntzS1Alg, ?_, ?_, ?_⟩
      · exact (((differentiable_const Complex.I).mul differentiable_id).mul
          (differentiable_const (Real.log p₁ : ℂ))).cexp.smul (differentiable_const cuntzS1Alg)
      · intro t
        dsimp only
        rw [(cuntzKmsFlow_spec p₁ p₂ t).1]
        unfold kmsPhase
        have harg : Complex.I * (t : ℂ) * (Real.log p₁ : ℂ) =
            Complex.I * ((t * Real.log p₁ : ℝ) : ℂ) := by push_cast; ring
        rw [harg]
      · intro a
        dsimp only
        have hexp : Complex.exp (Complex.I * (-Complex.I) * (Real.log p₁ : ℂ)) = (p₁ : ℂ) := by
          have h1 : Complex.I * (-Complex.I) * (Real.log p₁ : ℂ) = (Real.log p₁ : ℂ) := by
            ring_nf; simp
          rw [h1, ← Complex.ofReal_exp, Real.exp_log hp₁]
        rw [hexp, hω₀_eq, hω₀_eq, (hkms cuntzS1Alg hs1S).2 a, hσ1]
    · refine ⟨fun z ↦ Complex.exp (Complex.I * z * (Real.log p₂ : ℂ)) • cuntzS2Alg, ?_, ?_, ?_⟩
      · exact (((differentiable_const Complex.I).mul differentiable_id).mul
          (differentiable_const (Real.log p₂ : ℂ))).cexp.smul (differentiable_const cuntzS2Alg)
      · intro t
        dsimp only
        rw [(cuntzKmsFlow_spec p₁ p₂ t).2]
        unfold kmsPhase
        have harg : Complex.I * (t : ℂ) * (Real.log p₂ : ℂ) =
            Complex.I * ((t * Real.log p₂ : ℝ) : ℂ) := by push_cast; ring
        rw [harg]
      · intro a
        dsimp only
        have hexp : Complex.exp (Complex.I * (-Complex.I) * (Real.log p₂ : ℂ)) = (p₂ : ℂ) := by
          have h1 : Complex.I * (-Complex.I) * (Real.log p₂ : ℂ) = (Real.log p₂ : ℂ) := by
            ring_nf; simp
          rw [h1, ← Complex.ofReal_exp, Real.exp_log hp₂]
        rw [hexp, hω₀_eq, hω₀_eq, (hkms cuntzS2Alg hs2S).2 a, hσ2]
    · refine ⟨fun z ↦ Complex.exp (-Complex.I * z * (Real.log p₁ : ℂ)) • star cuntzS1Alg,
        ?_, ?_, ?_⟩
      · exact (((differentiable_const (-Complex.I)).mul differentiable_id).mul
          (differentiable_const (Real.log p₁ : ℂ))).cexp.smul
          (differentiable_const (star cuntzS1Alg))
      · intro t
        dsimp only
        rw [map_star, (cuntzKmsFlow_spec p₁ p₂ t).1, star_smul]
        unfold kmsPhase
        have harg : Complex.exp (-Complex.I * (t : ℂ) * (Real.log p₁ : ℂ)) =
            star (Complex.exp (Complex.I * ((t * Real.log p₁ : ℝ) : ℂ))) := by
          rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
          congr 1; push_cast; ring
        rw [harg]
      · intro a
        dsimp only
        have hexp :
            Complex.exp (-Complex.I * (-Complex.I) * (Real.log p₁ : ℂ)) = (p₁ : ℂ)⁻¹ := by
          have h1 : -Complex.I * (-Complex.I) * (Real.log p₁ : ℂ) = -(Real.log p₁ : ℂ) := by
            ring_nf; simp
          rw [h1, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hp₁]
        rw [hexp, hω₀_eq, hω₀_eq, (hkms (star cuntzS1Alg) hs1starS).2 a, hσ1s]
    · refine ⟨fun z ↦ Complex.exp (-Complex.I * z * (Real.log p₂ : ℂ)) • star cuntzS2Alg,
        ?_, ?_, ?_⟩
      · exact (((differentiable_const (-Complex.I)).mul differentiable_id).mul
          (differentiable_const (Real.log p₂ : ℂ))).cexp.smul
          (differentiable_const (star cuntzS2Alg))
      · intro t
        dsimp only
        rw [map_star, (cuntzKmsFlow_spec p₁ p₂ t).2, star_smul]
        unfold kmsPhase
        have harg : Complex.exp (-Complex.I * (t : ℂ) * (Real.log p₂ : ℂ)) =
            star (Complex.exp (Complex.I * ((t * Real.log p₂ : ℝ) : ℂ))) := by
          rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
          congr 1; push_cast; ring
        rw [harg]
      · intro a
        dsimp only
        have hexp :
            Complex.exp (-Complex.I * (-Complex.I) * (Real.log p₂ : ℂ)) = (p₂ : ℂ)⁻¹ := by
          have h1 : -Complex.I * (-Complex.I) * (Real.log p₂ : ℂ) = -(Real.log p₂ : ℂ) := by
            ring_nf; simp
          rw [h1, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hp₂]
        rw [hexp, hω₀_eq, hω₀_eq, (hkms (star cuntzS2Alg) hs2starS).2 a, hσ2s]
  · intro r
    refine ⟨fun _ ↦ algebraMap ℂ CuntzAlg r, differentiable_const _, fun t ↦ ?_, fun a ↦ ?_⟩
    · dsimp only
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    · dsimp only
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · intro x y _ _ ⟨Fx, hFx, hFx_t, hFx_kms⟩ ⟨Fy, hFy, hFy_t, hFy_kms⟩
    refine ⟨fun z ↦ Fx z + Fy z, hFx.add hFy, fun t ↦ ?_, fun a ↦ ?_⟩
    · dsimp only; rw [hFx_t t, hFy_t t, map_add]
    · dsimp only; rw [add_mul, mul_add, map_add, map_add, hFx_kms a, hFy_kms a]
  · intro x y _ _ ⟨Fx, hFx, hFx_t, hFx_kms⟩ ⟨Fy, hFy, hFy_t, hFy_kms⟩
    refine ⟨fun z ↦ Fx z * Fy z, hFx.mul hFy, fun t ↦ ?_, fun a ↦ ?_⟩
    · dsimp only; rw [hFx_t t, hFy_t t, map_mul]
    · dsimp only
      rw [mul_assoc, hFx_kms (y * a), mul_assoc, hFy_kms (a * Fx (-Complex.I)), mul_assoc]

private theorem transport_analytic_kms (B : BoundedSystem.{u}) (Ψ : B.Alg ≃⋆ₐ[ℂ] CuntzAlg)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp_sum : p₁ + p₂ = 1)
    (ω₀ : StrongDual ℂ CuntzAlg)
    (hergodic₀ : ∀ φ : StrongDual ℂ CuntzAlg, φ 1 = 1 →
      (∀ y : CuntzAlg, φ (cuntzTransfer cuntzSignAut p₁ p₂ y) = φ y) → φ = ω₀)
    (U : B.Alg →L[ℂ] CuntzAlg) (Uinv : CuntzAlg →L[ℂ] B.Alg)
    (hU : ∀ x : B.Alg, U x = Ψ x) (hUinv : ∀ z : CuntzAlg, Uinv z = Ψ.symm z) :
    ∃ S : StarSubalgebra ℂ B.Alg, Dense (S : Set B.Alg) ∧
      ∀ a : B.Alg, ∀ b ∈ S,
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
          (∀ t : ℝ, f (t : ℂ) = (ω₀.comp U) (a * Ψ.symm (cuntzKmsFlow p₁ p₂ t (Ψ b)))) ∧
          f (-Complex.I) = (ω₀.comp U) (b * a) := by
  rcases cuntzKmsFlow_analytic_kms hp₁ hp₂ hp_sum ω₀ hergodic₀ with ⟨S₀, hS₀_dense, hanalytic⟩
  let S : StarSubalgebra ℂ B.Alg := S₀.comap Ψ.toStarAlgHom
  have hS_dense : Dense (S : Set B.Alg) := by
    rw [dense_iff_inter_open]
    intro V hV ⟨x, hx⟩
    have hV' : IsOpen (Uinv ⁻¹' V) := hV.preimage Uinv.continuous
    have hne' : (Uinv ⁻¹' V).Nonempty :=
      ⟨Ψ x, by change Uinv (Ψ x) ∈ V; rw [hUinv, Ψ.symm_apply_apply]; exact hx⟩
    rcases hS₀_dense.inter_open_nonempty (Uinv ⁻¹' V) hV' hne' with ⟨z, hzV, hzS⟩
    exact ⟨Ψ.symm z, by rwa [← hUinv z], by change Ψ (Ψ.symm z) ∈ S₀; rwa [Ψ.apply_symm_apply]⟩
  refine ⟨S, hS_dense, fun a b hb ↦ ?_⟩
  rcases hanalytic (Ψ b) hb with ⟨F, hF, hFt, hFkms⟩
  refine ⟨fun z ↦ ω₀ (Ψ a * F z), ?_, ?_, ?_⟩
  · exact ω₀.differentiable.comp ((leftMulCLM (B := cuntzModel) (Ψ a)).differentiable.comp hF)
  · intro t
    dsimp only
    rw [hFt t]
    change ω₀ (Ψ a * cuntzKmsFlow p₁ p₂ t (Ψ b)) =
      ω₀ (U (a * Ψ.symm (cuntzKmsFlow p₁ p₂ t (Ψ b))))
    rw [hU, map_mul Ψ, Ψ.apply_symm_apply]
  · dsimp only
    rw [← hFkms (Ψ a)]
    change ω₀ (Ψ b * Ψ a) = ω₀ (U (b * a))
    rw [hU, map_mul Ψ]

/-- For any weight pair `0 < p₁, 0 < p₂, p₁ + p₂ = 1`, there exist a strongly continuous 1-parameter
`*-automorphism` group `σ`, a generator `L`, a norm-continuous completely positive semigroup
`P s = exp (s • L)`, and a faithful Hermitian KMS state `ω` such that `σ` is a nontrivial strongly
continuous 1-parameter `*-automorphism` group preserving `ω`, commuting with `P_s`, and satisfying
the KMS boundary condition on a dense `*-subalgebra` `S` (for every `a : B.Alg` and `b ∈ S`, there
is an `f : ℂ → ℂ` with `f t = ω (a * σ t b)` on `ℝ` and `f (-i) = ω (b * a)`), `P_s` is
step-count-free (`P 0 = 1`, `P_s ∘ P_t = P_{s+t}`, `d/ds P_s = P_s ∘ L`), unital, star-preserving,
completely positive (at every matrix order `n : ℕ`), norm `1` for `s ≥ 0`, preserves `ω`, and
relaxes `P_s y → ω y • 1` as `s → ∞` (with invariant state `ω`), the `ω`-variance
`(ω (star (P_s y) * P_s y)).re` has derivative `-(ω (genCarreDuChamp L (P_s y))).re ≤ 0`, is
monotonically non-increasing in `s`, and decays off the scalar IR fixed point `ℂ · 1`. -/
theorem exists_boundedSystem_modular_flow_and_rg_semigroup (B : BoundedSystem.{u})
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp_sum : p₁ + p₂ = 1) :
    ∃ (σ : ℝ → B.Alg ≃⋆ₐ[ℂ] B.Alg) (L : B.Alg →L[ℂ] B.Alg)
      (P : ℝ → B.Alg →L[ℂ] B.Alg) (ω : StrongDual ℂ B.Alg),
      σ 0 = StarAlgEquiv.refl ℂ B.Alg ∧
      (∀ t s : ℝ, (σ t).trans (σ s) = σ (t + s)) ∧
      (∀ y : B.Alg, Continuous (fun t : ℝ ↦ σ t y)) ∧
      (∃ t : ℝ, σ t ≠ StarAlgEquiv.refl ℂ B.Alg) ∧
      (∀ (t : ℝ) (y : B.Alg), ω (σ t y) = ω y) ∧
      (∃ S : StarSubalgebra ℂ B.Alg, Dense (S : Set B.Alg) ∧
        ∀ a : B.Alg, ∀ b ∈ S,
          ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
            (∀ t : ℝ, f (t : ℂ) = ω (a * σ t b)) ∧
            f (-Complex.I) = ω (b * a)) ∧
      (∀ (s t : ℝ) (y : B.Alg), P s (σ t y) = σ t (P s y)) ∧
      P 0 = 1 ∧
      (∀ s t : ℝ, (P s).comp (P t) = P (s + t)) ∧
      (∀ s : ℝ, HasDerivAt P (P s * L) s) ∧
      (∀ s : ℝ, 0 ≤ s → P s 1 = 1 ∧ IsStarPreserving (P s) ∧ IsPositiveMap (P s) ∧
        (∀ ε : ℝ, 0 < ε → ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
          ‖P s - stinespringOp (B := B) K α‖ < ε) ∧
        ‖P s‖ = 1) ∧
      (ω 1 = 1 ∧ IsHermitianFunctional ω ∧ IsFaithfulState ω) ∧
      (∀ (s : ℝ) (y : B.Alg), ω (P s y) = ω y) ∧
      (∀ y : B.Alg, Filter.Tendsto (fun s : ℝ ↦ P s y) Filter.atTop (nhds (ω y • (1 : B.Alg)))) ∧
      (∀ φ : StrongDual ℂ B.Alg, φ 1 = 1 → (∀ s : ℝ, 0 ≤ s → ∀ y : B.Alg, φ (P s y) = φ y) →
        φ = ω) ∧
      (∀ (s : ℝ) (y : B.Alg),
        HasDerivAt (fun u : ℝ ↦ (ω (star (P u y) * P u y)).re)
          (-(ω (genCarreDuChamp L (P s y))).re) s) ∧
      (∀ z : B.Alg, 0 ≤ (ω (genCarreDuChamp L z)).re) ∧
      (∀ z : B.Alg, (ω (genCarreDuChamp L z)).re = 0 → z = ω z • (1 : B.Alg)) ∧
      (∀ y : B.Alg, Antitone (fun s : ℝ ↦ (ω (star (P s y) * P s y)).re)) := by
  rcases exists_cuntzTransfer_kms_relaxation hp₁ hp₂ hp_sum with
    ⟨ω₀, hω₀1, _, _, hω₀_herm, hω₀_faith, hω₀T, hrelax₀, hergodic₀⟩
  have hch₀ := cuntzTransfer_quantum_channel cuntzSignAut hp₁ hp₂ hp_sum
  rcases iso_cuntzModel B with ⟨Ψ⟩
  let U : B.Alg →L[ℂ] CuntzAlg :=
    Ψ.toStarAlgHom.toLinearMap.mkContinuous 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le Ψ.toStarAlgHom.toNonUnitalStarAlgHom x
  let Uinv : CuntzAlg →L[ℂ] B.Alg :=
    Ψ.symm.toStarAlgHom.toLinearMap.mkContinuous 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le Ψ.symm.toStarAlgHom.toNonUnitalStarAlgHom x
  let T₀ : CuntzAlg →L[ℂ] CuntzAlg := cuntzTransfer cuntzSignAut p₁ p₂
  let T : B.Alg →L[ℂ] B.Alg := Uinv.comp (T₀.comp U)
  let L : B.Alg →L[ℂ] B.Alg := T - 1
  let P : ℝ → B.Alg →L[ℂ] B.Alg := fun s ↦ NormedSpace.exp (s • L)
  let ω : StrongDual ℂ B.Alg := ω₀.comp U
  let σ : ℝ → B.Alg ≃⋆ₐ[ℂ] B.Alg := fun t ↦ (Ψ.trans (cuntzKmsFlow p₁ p₂ t)).trans Ψ.symm
  have hT_pow : ∀ (n : ℕ) (y : B.Alg), (T ^ n) y = Uinv ((T₀ ^ n) (U y)) := by
    intro n
    induction n with
    | zero => intro y; change y = Ψ.symm (Ψ y); exact (Ψ.symm_apply_apply y).symm
    | succ n ih =>
      intro y
      rw [pow_succ', pow_succ']
      change T ((T ^ n) y) = Uinv (T₀ ((T₀ ^ n) (U y)))
      rw [ih]
      change Ψ.symm (T₀ (Ψ (Ψ.symm ((T₀ ^ n) (Ψ y))))) = Ψ.symm (T₀ ((T₀ ^ n) (Ψ y)))
      rw [Ψ.apply_symm_apply]
  have hT1 : T 1 = 1 := by
    change Ψ.symm (T₀ (Ψ 1)) = 1
    rw [map_one, hch₀.1, map_one]
  have hTstar : IsStarPreserving T := fun y ↦ by
    change Ψ.symm (T₀ (Ψ (star y))) = star (Ψ.symm (T₀ (Ψ y)))
    have hchstar : T₀ (star (Ψ y)) = star (T₀ (Ψ y)) := hch₀.2.1 (Ψ y)
    rw [map_star, hchstar, map_star]
  have hTnorm_le : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun y ↦ ?_
    calc ‖T y‖ = ‖Uinv (T₀ (U y))‖ := rfl
      _ ≤ ‖T₀ (U y)‖ := by
          change ‖Ψ.symm (T₀ (U y))‖ ≤ ‖T₀ (U y)‖
          exact NonUnitalStarAlgHom.norm_apply_le
            Ψ.symm.toStarAlgHom.toNonUnitalStarAlgHom (T₀ (U y))
      _ ≤ ‖T₀‖ * ‖U y‖ := T₀.le_opNorm (U y)
      _ = 1 * ‖U y‖ := by rw [hch₀.2.2.1]
      _ = ‖U y‖ := one_mul _
      _ ≤ 1 * ‖y‖ := by
          change ‖Ψ y‖ ≤ 1 * ‖y‖
          rw [one_mul]
          exact NonUnitalStarAlgHom.norm_apply_le Ψ.toStarAlgHom.toNonUnitalStarAlgHom y
  have hTKS : IsKadisonSchwarz T := fun y ↦ by
    have h0 := cuntzTransfer_signAut_kadisonSchwarz hp₁ hp₂ hp_sum (Ψ y)
    have hnonneg : (0 : CuntzAlg) ≤ T₀ (star (Ψ y) * Ψ y) - T₀ (star (Ψ y)) * T₀ (Ψ y) :=
      sub_nonneg.mpr h0
    rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hnonneg with ⟨z, hz⟩
    have hmap := congrArg Ψ.symm hz
    rw [map_sub Ψ.symm, map_mul Ψ.symm, map_mul Ψ.symm, map_star Ψ.symm] at hmap
    apply sub_nonneg.mp
    change (0 : B.Alg) ≤
      Ψ.symm (T₀ (Ψ (star y * y))) - Ψ.symm (T₀ (Ψ (star y))) * Ψ.symm (T₀ (Ψ y))
    rw [map_mul Ψ, map_star Ψ, hmap]
    exact star_mul_self_nonneg (Ψ.symm z)
  have hTpos : IsPositiveMap T := fun y hy ↦ by
    rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy with ⟨z, rfl⟩
    have h := hTKS z
    exact le_trans (by rw [hTstar z]; exact star_mul_self_nonneg (T z)) h
  have hω1 : ω 1 = 1 := by change ω₀ (Ψ 1) = 1; rw [map_one, hω₀1]
  have hω_herm : IsHermitianFunctional ω := fun y ↦ by
    change ω₀ (Ψ (star y)) = star (ω₀ (Ψ y))
    rw [map_star]; exact hω₀_herm (Ψ y)
  have hω_faith : IsFaithfulState ω := fun y hy h0 ↦ by
    have hΨy : (0 : CuntzAlg) ≤ Ψ y := by
      rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy with ⟨z, rfl⟩
      rw [map_mul, map_star]; exact star_mul_self_nonneg (Ψ z)
    have hz0 : Ψ y = 0 := hω₀_faith (Ψ y) hΨy h0
    simpa [map_zero] using congrArg Ψ.symm hz0
  have hωT : ∀ y : B.Alg, ω (T y) = ω y := fun y ↦ by
    change ω₀ (Ψ (Ψ.symm (T₀ (Ψ y)))) = ω₀ (Ψ y)
    rw [Ψ.apply_symm_apply]; exact hω₀T (Ψ y)
  have hrelax : ∀ y : B.Alg,
      Filter.Tendsto (fun n : ℕ ↦ (T ^ n) y) Filter.atTop (nhds (ω y • (1 : B.Alg))) := fun y ↦ by
    have h1 := (Uinv.continuous.tendsto (ω₀ (U y) • (1 : CuntzAlg))).comp (hrelax₀ (U y))
    have heq : (fun n : ℕ ↦ (T ^ n) y) = Uinv ∘ fun n : ℕ ↦ (T₀ ^ n) (U y) :=
      funext fun n ↦ hT_pow n y
    rw [heq]
    have hlim : Uinv (ω₀ (U y) • (1 : CuntzAlg)) = ω y • (1 : B.Alg) := by
      rw [map_smul]; change ω y • Ψ.symm 1 = ω y • (1 : B.Alg); rw [map_one]
    rwa [hlim] at h1
  have hωpos_im : ∀ a : B.Alg, (0 : B.Alg) ≤ a → 0 ≤ (ω a).re ∧ (ω a).im = 0 := by
    intro a ha
    have him : (ω a).im = 0 := by
      rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha with ⟨z, rfl⟩
      have hsa : star (star z * z) = star z * z := by simp
      have hconj : star (ω (star z * z)) = ω (star z * z) := by
        rw [← hω_herm, hsa]
      have hconj_im := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at hconj_im
      linarith
    have hpow_pos : ∀ n : ℕ, (0 : B.Alg) ≤ (T ^ n) a := by
      intro n
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        rw [clm_pow_succ_apply]
        exact hTpos _ ih
    have hlim_pos : (0 : B.Alg) ≤ ω a • (1 : B.Alg) :=
      CStarAlgebra.isClosed_nonneg.mem_of_tendsto (hrelax a) (Filter.Eventually.of_forall hpow_pos)
    have hre : 0 ≤ (ω a).re := by
      by_contra hlt
      push Not at hlt
      have hωeq : ω a = ((ω a).re : ℂ) := Complex.ext rfl (by simpa using him)
      have hneg_pos : (0 : B.Alg) ≤ -(ω a • (1 : B.Alg)) := by
        have h1pos : (0 : B.Alg) ≤ 1 := by simp
        have hneg_c : (0 : ℂ) ≤ ((-(ω a).re : ℝ) : ℂ) :=
          Complex.le_def.mpr ⟨by simpa using (neg_pos.mpr hlt).le, by simp⟩
        have hsmul := smul_nonneg hneg_c h1pos
        have heq : ((-(ω a).re : ℝ) : ℂ) • (1 : B.Alg) = -(ω a • (1 : B.Alg)) := by
          rw [Complex.ofReal_neg, neg_smul, ← hωeq]
        rwa [heq] at hsmul
      have hzero : ω a • (1 : B.Alg) = 0 :=
        le_antisymm (neg_nonneg.mp hneg_pos) hlim_pos
      have hωzero : ω a = 0 := by
        have h := congrArg ω hzero
        simpa [map_smul, hω1] using h
      rw [hωzero] at hlt
      exact lt_irrefl (0 : ℝ) hlt
    exact ⟨hre, him⟩
  have hσ0 : σ 0 = StarAlgEquiv.refl ℂ B.Alg := by
    apply StarAlgEquiv.ext
    intro y
    change Ψ.symm (cuntzKmsFlow p₁ p₂ 0 (Ψ y)) = y
    rw [cuntzKmsFlow_zero]
    exact Ψ.symm_apply_apply y
  have hσadd : ∀ t s : ℝ, (σ t).trans (σ s) = σ (t + s) := fun t s ↦ by
    apply StarAlgEquiv.ext
    intro y
    change Ψ.symm (cuntzKmsFlow p₁ p₂ s (Ψ (Ψ.symm (cuntzKmsFlow p₁ p₂ t (Ψ y))))) =
      Ψ.symm (cuntzKmsFlow p₁ p₂ (t + s) (Ψ y))
    rw [Ψ.apply_symm_apply, ← cuntzKmsFlow_add p₁ p₂ t s]
    rfl
  have hσcont : ∀ y : B.Alg, Continuous (fun t : ℝ ↦ σ t y) := fun y ↦
    Uinv.continuous.comp (cuntzKmsFlow_continuous p₁ p₂ (Ψ y))
  have hσne : ∃ t : ℝ, σ t ≠ StarAlgEquiv.refl ℂ B.Alg := by
    rcases cuntzKmsFlow_nontrivial hp₁ hp₂ hp_sum with ⟨t, ht⟩
    refine ⟨t, fun h ↦ ht ?_⟩
    apply StarAlgEquiv.ext
    intro x
    have hx := congrArg (fun F : B.Alg ≃⋆ₐ[ℂ] B.Alg ↦ Ψ (F (Ψ.symm x))) h
    change Ψ (Ψ.symm (cuntzKmsFlow p₁ p₂ t (Ψ (Ψ.symm x)))) = Ψ (Ψ.symm x) at hx
    simpa [Ψ.apply_symm_apply] using hx
  have hσT : ∀ (t : ℝ) (y : B.Alg), T (σ t y) = σ t (T y) := fun t y ↦ by
    change Ψ.symm (T₀ (Ψ (Ψ.symm (cuntzKmsFlow p₁ p₂ t (Ψ y))))) =
      Ψ.symm (cuntzKmsFlow p₁ p₂ t (Ψ (Ψ.symm (T₀ (Ψ y)))))
    rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply, cuntzKmsFlow_comm_cuntzTransfer]
  have hωσ : ∀ (t : ℝ) (y : B.Alg), ω (σ t y) = ω y := fun t y ↦ by
    let φ₀ : StrongDual ℂ CuntzAlg := ω₀.comp (starAlgHomCLM (B := cuntzModel)
      (cuntzKmsFlow p₁ p₂ t).toStarAlgHom)
    have hφ₀1 : φ₀ 1 = 1 := by change ω₀ (cuntzKmsFlow p₁ p₂ t 1) = 1; rw [map_one, hω₀1]
    have hφ₀T : ∀ x : CuntzAlg, φ₀ (T₀ x) = φ₀ x := fun x ↦ by
      change ω₀ (cuntzKmsFlow p₁ p₂ t (T₀ x)) = ω₀ (cuntzKmsFlow p₁ p₂ t x)
      rw [← cuntzKmsFlow_comm_cuntzTransfer, hω₀T]
    have hφeq := hergodic₀ φ₀ hφ₀1 hφ₀T
    have h := congrArg (fun f : StrongDual ℂ CuntzAlg ↦ f (Ψ y)) hφeq
    change ω₀ (cuntzKmsFlow p₁ p₂ t (Ψ y)) = ω₀ (Ψ y) at h
    change ω₀ (Ψ (Ψ.symm (cuntzKmsFlow p₁ p₂ t (Ψ y)))) = ω₀ (Ψ y)
    rwa [Ψ.apply_symm_apply]
  have hPσ : ∀ (s t : ℝ) (y : B.Alg), P s (σ t y) = σ t (P s y) := fun s t y ↦ by
    have hLσ : ∀ z : B.Alg, L (σ t z) = σ t (L z) := fun z ↦ by
      change T (σ t z) - σ t z = σ t (T z - z)
      rw [hσT, map_sub]
    have hσ_rsmul : ∀ (r : ℝ) (z : B.Alg), σ t (r • z) = r • σ t z := fun r z ↦ by
      rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, map_smul]
    have hpow : ∀ n : ℕ, ((s • L) ^ n) (σ t y) = σ t (((s • L) ^ n) y) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [clm_pow_succ_apply, clm_pow_succ_apply, ih]
        simp only [FunLike.coe_smul, Pi.smul_apply, hLσ, hσ_rsmul]
    have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • L) ^ n) (σ t y)) (P s (σ t y)) :=
      (clm_expSeries_hasSum (s • L)).map (ContinuousLinearMap.apply ℂ B.Alg (σ t y))
        (ContinuousLinearMap.apply ℂ B.Alg (σ t y)).continuous
    have h2 : HasSum (fun n : ℕ ↦ σ t (((n.factorial : ℝ)⁻¹ • (s • L) ^ n) y)) (σ t (P s y)) :=
      ((clm_expSeries_hasSum (s • L)).map (ContinuousLinearMap.apply ℂ B.Alg y)
        (ContinuousLinearMap.apply ℂ B.Alg y).continuous).map
        (starAlgHomCLM (σ t).toStarAlgHom) (starAlgHomCLM (σ t).toStarAlgHom).continuous
    have heq : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • L) ^ n) (σ t y)) =
        (fun n : ℕ ↦ σ t (((n.factorial : ℝ)⁻¹ • (s • L) ^ n) y)) := by
      ext n
      simp only [FunLike.coe_smul, Pi.smul_apply, hpow, hσ_rsmul]
    rw [heq] at h1
    exact h1.unique h2
  have hP0 : P 0 = 1 := by simp [P]
  have hPadd : ∀ s t : ℝ, (P s).comp (P t) = P (s + t) := fun s t ↦ by
    change NormedSpace.exp (s • L) * NormedSpace.exp (t • L) = NormedSpace.exp ((s + t) • L)
    rw [add_smul, clm_exp_add_of_commute ((Commute.refl L).smul_left s |>.smul_right t)]
  have hPderiv : ∀ s : ℝ, HasDerivAt P (P s * L) s := fun s ↦ hasDerivAt_exp_smul_const L s
  have hPprops : ∀ s : ℝ, 0 ≤ s →
      P s 1 = 1 ∧ IsStarPreserving (P s) ∧ IsPositiveMap (P s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
        ‖P s - stinespringOp (B := B) K α‖ < ε) ∧
      ‖P s‖ = 1 := fun s hs ↦ by
    have hP_eq : P s = Real.exp (-s) • NormedSpace.exp (s • T) := exp_sub_one_eq_smul_exp T s
    have hT_rsmul : ∀ (r : ℝ) (z : B.Alg), T (r • z) = r • T z := fun r z ↦ by
      rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, map_smul]
    have hpow1 : ∀ n : ℕ, ((s • T) ^ n) 1 = (s ^ n) • (1 : B.Alg) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [clm_pow_succ_apply, ih, FunLike.coe_smul, Pi.smul_apply, hT_rsmul, hT1,
          smul_smul, pow_succ']
    have hP1 : P s 1 = 1 := by
      have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • T) ^ n) 1)
          (NormedSpace.exp (s • T) 1) :=
        (clm_expSeries_hasSum (s • T)).map (ContinuousLinearMap.apply ℂ B.Alg 1)
          (ContinuousLinearMap.apply ℂ B.Alg 1).continuous
      have h2 : HasSum (fun n : ℕ ↦ (s ^ n / (n.factorial : ℝ)) • (1 : B.Alg))
          (Real.exp s • (1 : B.Alg)) :=
        (real_expSeries_hasSum s).smul_const (1 : B.Alg)
      have heq : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • T) ^ n) 1) =
          (fun n : ℕ ↦ (s ^ n / (n.factorial : ℝ)) • (1 : B.Alg)) := by
        ext n
        rw [FunLike.coe_smul, Pi.smul_apply, hpow1, smul_smul, div_eq_inv_mul]
      rw [heq] at h1
      have hexp1 := h1.unique h2
      rw [hP_eq, FunLike.coe_smul, Pi.smul_apply, hexp1, smul_smul, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_smul]
    have hPstar : IsStarPreserving (P s) := fun y ↦ by
      have hpow : ∀ n : ℕ, ((s • T) ^ n) (star y) = star (((s • T) ^ n) y) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [clm_pow_succ_apply, clm_pow_succ_apply, ih]
          simp only [FunLike.coe_smul, Pi.smul_apply, real_smul_star]
          rw [hTstar]
      have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • T) ^ n) (star y))
          (NormedSpace.exp (s • T) (star y)) :=
        (clm_expSeries_hasSum (s • T)).map (ContinuousLinearMap.apply ℂ B.Alg (star y))
          (ContinuousLinearMap.apply ℂ B.Alg (star y)).continuous
      have h2 : HasSum (fun n : ℕ ↦ star (((n.factorial : ℝ)⁻¹ • (s • T) ^ n) y))
          (star (NormedSpace.exp (s • T) y)) :=
        ((clm_expSeries_hasSum (s • T)).map (ContinuousLinearMap.apply ℂ B.Alg y)
          (ContinuousLinearMap.apply ℂ B.Alg y).continuous).map
          (starAddEquiv : B.Alg ≃+ B.Alg) continuous_star
      have heq : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • T) ^ n) (star y)) =
          (fun n : ℕ ↦ star (((n.factorial : ℝ)⁻¹ • (s • T) ^ n) y)) := by
        ext n
        simp only [FunLike.coe_smul, Pi.smul_apply, hpow, real_smul_star]
      rw [heq] at h1
      rw [hP_eq]
      simp only [FunLike.coe_smul, Pi.smul_apply, h1.unique h2, real_smul_star]
    have hPpos : IsPositiveMap (P s) := fun y hy ↦ by
      have hpow_pos : ∀ n : ℕ, (0 : B.Alg) ≤ ((n.factorial : ℝ)⁻¹ • (s • T) ^ n) y := by
        intro n
        rw [smul_pow]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_smul]
        have hTn : (0 : B.Alg) ≤ (T ^ n) y := by
          induction n with
          | zero => simpa using hy
          | succ n ih => rw [clm_pow_succ_apply]; exact hTpos _ ih
        have hcoef : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ * s ^ n := by positivity
        have hcoef_c : (0 : ℂ) ≤ (((n.factorial : ℝ)⁻¹ * s ^ n : ℝ) : ℂ) :=
          Complex.le_def.mpr
            ⟨by rw [Complex.ofReal_re]; exact hcoef, by rw [Complex.ofReal_im]; rfl⟩
        rw [real_smul_eq_complex_smul]
        exact smul_nonneg hcoef_c hTn
      have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • T) ^ n) y)
          (NormedSpace.exp (s • T) y) :=
        (clm_expSeries_hasSum (s • T)).map (ContinuousLinearMap.apply ℂ B.Alg y)
          (ContinuousLinearMap.apply ℂ B.Alg y).continuous
      have hexp_pos : (0 : B.Alg) ≤ NormedSpace.exp (s • T) y :=
        CStarAlgebra.isClosed_nonneg.mem_of_tendsto hsum
          (Filter.Eventually.of_forall fun S ↦ Finset.sum_nonneg fun n _ ↦ hpow_pos n)
      rw [hP_eq, FunLike.coe_smul, Pi.smul_apply, real_smul_eq_complex_smul]
      have hexp_c : (0 : ℂ) ≤ ((Real.exp (-s) : ℝ) : ℂ) :=
        Complex.le_def.mpr ⟨by rw [Complex.ofReal_re]; exact (Real.exp_pos (-s)).le,
          by rw [Complex.ofReal_im]; rfl⟩
      exact smul_nonneg hexp_c hexp_pos
    have hPnorm : ‖P s‖ = 1 := by
      have hle : ‖P s‖ ≤ 1 := by
        rw [hP_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos (-s)).le]
        have h1 : ‖NormedSpace.exp (s • T)‖ ≤ Real.exp ‖s • T‖ := clm_norm_exp_le (s • T)
        have h2 : ‖s • T‖ ≤ s := by
          rw [norm_smul, Real.norm_of_nonneg hs]
          exact mul_le_of_le_one_right hs hTnorm_le
        calc Real.exp (-s) * ‖NormedSpace.exp (s • T)‖
            ≤ Real.exp (-s) * Real.exp ‖s • T‖ :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-s)).le
          _ ≤ Real.exp (-s) * Real.exp s :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (Real.exp_pos (-s)).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hge : 1 ≤ ‖P s‖ := by
        have h := (P s).le_opNorm (1 : B.Alg)
        rw [hP1, norm_one, mul_one] at h
        exact h
      exact le_antisymm hle hge
    have hPcp : ∀ ε : ℝ, 0 < ε →
        ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
          ‖P s - stinespringOp (B := B) K α‖ < ε := by
      have hT_cp : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg),
          T = stinespringOp (B := B) K α := by
        have hT_eq : T =
            (p₁ : ℂ) • ((leftMulCLM (B := B) (star (Ψ.symm cuntzS1Alg))).comp
              (rightMulCLM (B := B) (Ψ.symm cuntzS1Alg))) +
            (p₂ : ℂ) • ((leftMulCLM (B := B) (star (Ψ.symm cuntzS2Alg))).comp
              (rightMulCLM (B := B) (Ψ.symm cuntzS2Alg))) := by
          ext x
          have hT0 : T₀ (Ψ x) =
              (p₁ : ℂ) • (star cuntzS1Alg * Ψ x * cuntzS1Alg) +
                (p₂ : ℂ) • (star cuntzS2Alg * Ψ x * cuntzS2Alg) := by
            change (p₁ : ℂ) • (star (cuntzSignAut cuntzS1Alg) * Ψ x * cuntzSignAut cuntzS1Alg) +
              (p₂ : ℂ) • (star (cuntzSignAut cuntzS2Alg) * Ψ x * cuntzSignAut cuntzS2Alg) = _
            simp only [cuntzSignAut_apply_s1, cuntzSignAut_apply_s2, star_neg, neg_mul, mul_neg,
              neg_neg]
          change Ψ.symm (T₀ (Ψ x)) =
            (p₁ : ℂ) • (star (Ψ.symm cuntzS1Alg) * (x * Ψ.symm cuntzS1Alg)) +
            (p₂ : ℂ) • (star (Ψ.symm cuntzS2Alg) * (x * Ψ.symm cuntzS2Alg))
          rw [hT0]
          simp only [map_add, map_smul, map_mul, map_star, Ψ.symm_apply_apply, mul_assoc]
        rw [hT_eq]
        exact stinespring_add (B := B) _ _
          (stinespring_smul (B := B) p₁ hp₁.le _ (stinespring_conj (B := B) _))
          (stinespring_smul (B := B) p₂ hp₂.le _ (stinespring_conj (B := B) _))
      rw [hP_eq]
      exact clm_exp_stinespring_closure T hs hT_cp
    exact ⟨hP1, hPstar, hPpos, hPcp, hPnorm⟩
  have hωP : ∀ (s : ℝ) (y : B.Alg), ω (P s y) = ω y := fun s y ↦ by
    have hω_rsmul : ∀ (r : ℝ) (z : B.Alg), ω (r • z) = r • ω z := fun r z ↦ by
      rw [real_smul_eq_complex_smul, map_smul, Complex.real_smul, smul_eq_mul]
    have hpow : ∀ n : ℕ, ω (((s • L) ^ n) y) = if n = 0 then ω y else 0 := by
      intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [clm_pow_succ_apply, FunLike.coe_smul, Pi.smul_apply, hω_rsmul]
        have hωL : ω (L (((s • L) ^ n) y)) = 0 := by
          change ω (T (((s • L) ^ n) y) - ((s • L) ^ n) y) = 0
          rw [map_sub, hωT, sub_self]
        rw [hωL, smul_zero]; rfl
    have h1 : HasSum (fun n : ℕ ↦ ω (((n.factorial : ℝ)⁻¹ • (s • L) ^ n) y)) (ω (P s y)) :=
      ((clm_expSeries_hasSum (s • L)).map (ContinuousLinearMap.apply ℂ B.Alg y)
        (ContinuousLinearMap.apply ℂ B.Alg y).continuous).map ω ω.continuous
    have h2 : HasSum (fun n : ℕ ↦ if n = 0 then ω y else 0) (ω y) := hasSum_ite_eq 0 (ω y)
    have heq : (fun n : ℕ ↦ ω (((n.factorial : ℝ)⁻¹ • (s • L) ^ n) y)) =
        (fun n : ℕ ↦ if n = 0 then ω y else 0) := by
      ext n
      rw [FunLike.coe_smul, Pi.smul_apply, hω_rsmul, hpow]
      cases n <;> simp
    rw [heq] at h1
    exact h1.unique h2
  have hPrelax : ∀ y : B.Alg,
      Filter.Tendsto (fun s : ℝ ↦ P s y) Filter.atTop (nhds (ω y • (1 : B.Alg))) :=
    fun y ↦ continuous_rg_semigroup_tendsto T ω hTnorm_le hrelax y
  have hPergodic : ∀ φ : StrongDual ℂ B.Alg, φ 1 = 1 →
      (∀ s : ℝ, 0 ≤ s → ∀ y : B.Alg, φ (P s y) = φ y) → φ = ω := fun φ hφ1 hφP ↦ by
    apply ContinuousLinearMap.ext
    intro y
    have h1 := (φ.continuous.tendsto (ω y • (1 : B.Alg))).comp (hPrelax y)
    have hconst : Filter.Tendsto (fun s : ℝ ↦ φ (P s y)) Filter.atTop (nhds (φ y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
      exact (hφP s hs y).symm
    have hlim := tendsto_nhds_unique hconst h1
    simpa [map_smul, hφ1] using hlim
  rcases continuous_rg_h_theorem T ω hTstar hTKS hωT
    (fun a ha ↦ (hωpos_im a ha).1) hω_faith (fun a ha ↦ (hωpos_im a ha).2) hrelax with
    ⟨hHderiv, hHnonneg, hHstrict, hHanti⟩
  have hσ_kms : ∃ S : StarSubalgebra ℂ B.Alg, Dense (S : Set B.Alg) ∧
      ∀ a : B.Alg, ∀ b ∈ S,
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
          (∀ t : ℝ, f (t : ℂ) = ω (a * σ t b)) ∧
          f (-Complex.I) = ω (b * a) :=
    transport_analytic_kms B Ψ hp₁ hp₂ hp_sum ω₀ hergodic₀ U Uinv (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨σ, L, P, ω, hσ0, hσadd, hσcont, hσne, hωσ, hσ_kms, hPσ, hP0, hPadd, hPderiv, hPprops,
    ⟨hω1, hω_herm, hω_faith⟩, hωP, hPrelax, hPergodic, hHderiv, hHnonneg, hHstrict, hHanti⟩

private theorem levySubordSemigroup_adOp_proj_formula (B : BoundedSystem.{u})
    {p : B.Alg} (hp_idem : p * p = p) (hp_norm : ‖p‖ ≤ 1)
    {c : ℝ} (hc : 2 < |c|) :
    let q : B.Alg := 1 - p
    let lamP : ℂ := (Complex.I * (c : ℂ)) / ((c : ℂ) - Complex.I)
    let lamM : ℂ := (-Complex.I * (c : ℂ)) / ((c : ℂ) + Complex.I)
    ∀ x : B.Alg,
      levySubordSemigroup (B := B) ((c : ℂ) • (1 : B.Alg →L[ℂ] B.Alg))
          (adOp (B := B) (Complex.I • p)) x =
        p * x * p + q * x * q +
          Complex.exp lamP • (p * x * q) + Complex.exp lamM • (q * x * p) := by
  intro q lamP lamM
  have hc_ne : (c : ℂ) ≠ 0 := by
    have h0 : c ≠ 0 := by intro h; rw [h, abs_zero] at hc; linarith
    exact Complex.ofReal_ne_zero.mpr h0
  have hcmI : (c : ℂ) - Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hcpI : (c : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  let S : B.Alg →L[ℂ] B.Alg := (c : ℂ) • (1 : B.Alg →L[ℂ] B.Alg)
  let Sinv : B.Alg →L[ℂ] B.Alg := (c : ℂ)⁻¹ • (1 : B.Alg →L[ℂ] B.Alg)
  let D : B.Alg →L[ℂ] B.Alg := adOp (B := B) (Complex.I • p)
  have hSL : Sinv.comp S = 1 := by
    ext x
    change (c : ℂ)⁻¹ • ((c : ℂ) • x) = x
    rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hSR : S.comp Sinv = 1 := by
    ext x
    change (c : ℂ) • ((c : ℂ)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  have hnormD : ‖Sinv.comp D‖ < 1 := by
    have hbound : ‖Sinv.comp D‖ ≤ 2 / |c| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x ↦ ?_)
      change ‖(c : ℂ)⁻¹ • (Complex.I • p * x - x * (Complex.I • p))‖ ≤ (2 / |c|) * ‖x‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, smul_mul_assoc,
        mul_smul_comm, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
      have hsub : ‖p * x - x * p‖ ≤ 2 * ‖x‖ := by
        calc ‖p * x - x * p‖ ≤ ‖p * x‖ + ‖x * p‖ := norm_sub_le _ _
          _ ≤ ‖p‖ * ‖x‖ + ‖x‖ * ‖p‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ 1 * ‖x‖ + ‖x‖ * 1 := add_le_add
              (mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hp_norm (norm_nonneg _))
          _ = 2 * ‖x‖ := by ring
      calc |c|⁻¹ * ‖p * x - x * p‖ ≤ |c|⁻¹ * (2 * ‖x‖) :=
            mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (abs_nonneg _))
        _ = (2 / |c|) * ‖x‖ := by ring
    have hlt : 2 / |c| < 1 := (div_lt_one (by linarith)).mpr hc
    exact lt_of_le_of_lt hbound hlt
  have hspec := markovResolvent_spec_of_norm_lt hSL hSR hnormD
  have hres_left : ∀ y : B.Alg, markovResolvent S D ((S - D) y) = y := fun y ↦
    congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T y) hspec.1
  have hpq : p * q = 0 := by dsimp only [q]; rw [mul_sub, mul_one, hp_idem, sub_self]
  have hqp : q * p = 0 := by dsimp only [q]; rw [sub_mul, one_mul, hp_idem, sub_self]
  have hqq : q * q = q := by
    dsimp only [q]; rw [mul_sub, mul_one, sub_mul, one_mul, hp_idem]; abel
  have hD_pp : ∀ x : B.Alg, D (p * x * p) = 0 := fun x ↦ by
    change Complex.I • p * (p * x * p) - (p * x * p) * (Complex.I • p) = 0
    have hL : p * (p * x * p) = p * x * p := by
      simp only [← mul_assoc, hp_idem]
    have hR : (p * x * p) * p = p * x * p := by
      rw [mul_assoc (p * x) p p, hp_idem]
    rw [smul_mul_assoc, mul_smul_comm, hL, hR, sub_self]
  have hD_qq : ∀ x : B.Alg, D (q * x * q) = 0 := fun x ↦ by
    change Complex.I • p * (q * x * q) - (q * x * q) * (Complex.I • p) = 0
    have hL : p * (q * x * q) = 0 := by
      rw [← mul_assoc, ← mul_assoc, hpq, zero_mul, zero_mul]
    have hR : (q * x * q) * p = 0 := by
      rw [mul_assoc (q * x) q p, hqp, mul_zero]
    rw [smul_mul_assoc, mul_smul_comm, hL, hR, smul_zero, sub_self]
  have hD_pq : ∀ x : B.Alg, D (p * x * q) = Complex.I • (p * x * q) := fun x ↦ by
    change Complex.I • p * (p * x * q) - (p * x * q) * (Complex.I • p) = Complex.I • (p * x * q)
    have hL : p * (p * x * q) = p * x * q := by
      simp only [← mul_assoc, hp_idem]
    have hR : (p * x * q) * p = 0 := by
      rw [mul_assoc (p * x) q p, hqp, mul_zero]
    rw [smul_mul_assoc, mul_smul_comm, hL, hR, smul_zero, sub_zero]
  have hD_qp : ∀ x : B.Alg, D (q * x * p) = (-Complex.I) • (q * x * p) := fun x ↦ by
    change Complex.I • p * (q * x * p) - (q * x * p) * (Complex.I • p) =
      (-Complex.I) • (q * x * p)
    have hL : p * (q * x * p) = 0 := by
      rw [← mul_assoc, ← mul_assoc, hpq, zero_mul, zero_mul]
    have hR : (q * x * p) * p = q * x * p := by
      rw [mul_assoc (q * x) p p, hp_idem]
    rw [smul_mul_assoc, mul_smul_comm, hL, hR, smul_zero, zero_sub, ← neg_smul]
  let L : B.Alg →L[ℂ] B.Alg := levySubordGen (B := B) S D
  have hL_pp : ∀ x : B.Alg, L (p * x * p) = 0 := fun x ↦ by
    have hSD : (S - D) (p * x * p) = (c : ℂ) • (p * x * p) := by
      change (c : ℂ) • (p * x * p) - D (p * x * p) = _
      rw [hD_pp, sub_zero]
    have hr : markovResolvent S D (S (p * x * p)) = p * x * p := by
      change markovResolvent S D ((c : ℂ) • (p * x * p)) = p * x * p
      rw [← hSD, hres_left]
    change D (markovResolvent S D (S (p * x * p))) = 0
    rw [hr, hD_pp]
  have hL_qq : ∀ x : B.Alg, L (q * x * q) = 0 := fun x ↦ by
    have hSD : (S - D) (q * x * q) = (c : ℂ) • (q * x * q) := by
      change (c : ℂ) • (q * x * q) - D (q * x * q) = _
      rw [hD_qq, sub_zero]
    have hr : markovResolvent S D (S (q * x * q)) = q * x * q := by
      change markovResolvent S D ((c : ℂ) • (q * x * q)) = q * x * q
      rw [← hSD, hres_left]
    change D (markovResolvent S D (S (q * x * q))) = 0
    rw [hr, hD_qq]
  have hL_pq : ∀ x : B.Alg, L (p * x * q) = lamP • (p * x * q) := fun x ↦ by
    have hSD : (S - D) (p * x * q) = ((c : ℂ) - Complex.I) • (p * x * q) := by
      change (c : ℂ) • (p * x * q) - D (p * x * q) = _
      rw [hD_pq, ← sub_smul]
    have hr1 : markovResolvent S D (((c : ℂ) - Complex.I) • (p * x * q)) = p * x * q := by
      rw [← hSD, hres_left]
    have hr : markovResolvent S D (S (p * x * q)) =
        ((c : ℂ) / ((c : ℂ) - Complex.I)) • (p * x * q) := by
      change markovResolvent S D ((c : ℂ) • (p * x * q)) = _
      have hsc : (c : ℂ) • (p * x * q) =
          ((c : ℂ) / ((c : ℂ) - Complex.I)) • (((c : ℂ) - Complex.I) • (p * x * q)) := by
        rw [smul_smul, div_mul_cancel₀ _ hcmI]
      rw [hsc, map_smul, hr1]
    change D (markovResolvent S D (S (p * x * q))) = lamP • (p * x * q)
    rw [hr, map_smul, hD_pq, smul_smul]
    congr 1
    dsimp only [lamP]
    ring
  have hL_qp : ∀ x : B.Alg, L (q * x * p) = lamM • (q * x * p) := fun x ↦ by
    have hSD : (S - D) (q * x * p) = ((c : ℂ) + Complex.I) • (q * x * p) := by
      change (c : ℂ) • (q * x * p) - D (q * x * p) = _
      rw [hD_qp, neg_smul, sub_neg_eq_add, ← add_smul]
    have hr1 : markovResolvent S D (((c : ℂ) + Complex.I) • (q * x * p)) = q * x * p := by
      rw [← hSD, hres_left]
    have hr : markovResolvent S D (S (q * x * p)) =
        ((c : ℂ) / ((c : ℂ) + Complex.I)) • (q * x * p) := by
      change markovResolvent S D ((c : ℂ) • (q * x * p)) = _
      have hsc : (c : ℂ) • (q * x * p) =
          ((c : ℂ) / ((c : ℂ) + Complex.I)) • (((c : ℂ) + Complex.I) • (q * x * p)) := by
        rw [smul_smul, div_mul_cancel₀ _ hcpI]
      rw [hsc, map_smul, hr1]
    change D (markovResolvent S D (S (q * x * p))) = lamM • (q * x * p)
    rw [hr, map_smul, hD_qp, smul_smul]
    congr 1
    dsimp only [lamM]
    ring
  have hexp_eig : ∀ (z : ℂ) (y : B.Alg), L y = z • y →
      NormedSpace.exp L y = Complex.exp z • y := fun z y hy ↦ by
    have hpow : ∀ n : ℕ, (L ^ n) y = z ^ n • y := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change L ((L ^ k) y) = z ^ (k + 1) • y
        rw [ih, map_smul, hy, smul_smul, ← pow_succ]
    have hsumL : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (L ^ n)) (NormedSpace.exp L) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      have hs := NormedSpace.expSeries_summable (𝕂 := ℂ) L
      simpa [NormedSpace.expSeries_apply_eq] using hs.hasSum
    have hev := (ContinuousLinearMap.apply ℂ B.Alg y).hasSum hsumL
    have hsumC : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * z ^ n) • y) (Complex.exp z • y) := by
      have hs : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * z ^ n) (Complex.exp z) := by
        rw [Complex.exp_eq_exp_ℂ]
        simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp z
      exact hs.smul_const y
    have heq : (fun n : ℕ ↦ ((ContinuousLinearMap.apply ℂ B.Alg y)
        (((n.factorial : ℂ)⁻¹) • (L ^ n)))) =
        (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * z ^ n) • y) := by
      ext n
      change ((n.factorial : ℂ)⁻¹) • ((L ^ n) y) = _
      rw [hpow n, smul_smul]
    rw [heq] at hev
    exact hev.unique hsumC
  intro x
  have hdecomp : x = p * x * p + q * x * q + p * x * q + q * x * p := by
    have h1 : p + q = 1 := by dsimp only [q]; abel
    calc x = (p + q) * x * (p + q) := by rw [h1, one_mul, mul_one]
      _ = p * x * p + q * x * q + p * x * q + q * x * p := by noncomm_ring
  have h00 : NormedSpace.exp L (p * x * p) = p * x * p := by
    simpa [Complex.exp_zero] using hexp_eig 0 (p * x * p) (by simpa using hL_pp x)
  have h11 : NormedSpace.exp L (q * x * q) = q * x * q := by
    simpa [Complex.exp_zero] using hexp_eig 0 (q * x * q) (by simpa using hL_qq x)
  have h01 : NormedSpace.exp L (p * x * q) = Complex.exp lamP • (p * x * q) :=
    hexp_eig lamP (p * x * q) (hL_pq x)
  have h10 : NormedSpace.exp L (q * x * p) = Complex.exp lamM • (q * x * p) :=
    hexp_eig lamM (q * x * p) (hL_qp x)
  change NormedSpace.exp L x = _
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, map_add, h00, h11, h01, h10]

/-- Complete positivity dichotomy on the `adOp` subordinated-semigroup branch for every
`BoundedSystem`: for any `c > 2`, there exists a nontrivial self-adjoint projection `p : B.Alg`
such that `levySubordSemigroup (c • 1) (adOp (I • p))` is a unital, star-preserving, completely
positive, strictly non-multiplicative quantum dephasing channel, whereas at the opposite shift
`-c` the map `levySubordSemigroup ((-c) • 1) (adOp (I • p))` remains unital and star-preserving
but fails positivity (`¬ IsPositiveMap`). -/
theorem exists_boundedSystem_levySubordSemigroup_adOp_dichotomy (B : BoundedSystem.{u})
    {c : ℝ} (hc : 2 < c) :
    ∃ p : B.Alg,
      IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧ p ≠ 1 ∧
      let Tp : B.Alg →L[ℂ] B.Alg :=
        levySubordSemigroup (B := B) ((c : ℂ) • (1 : B.Alg →L[ℂ] B.Alg))
          (adOp (B := B) (Complex.I • p))
      let Tm : B.Alg →L[ℂ] B.Alg :=
        levySubordSemigroup (B := B) (((-c : ℝ) : ℂ) • (1 : B.Alg →L[ℂ] B.Alg))
          (adOp (B := B) (Complex.I • p))
      Tp 1 = 1 ∧
      IsStarPreserving (B := B) Tp ∧
      IsPositiveMap (B := B) Tp ∧
      (∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg), Tp = stinespringOp (B := B) K α) ∧
      ¬ IsMultiplicativeMap (B := B) Tp ∧
      Tm 1 = 1 ∧
      IsStarPreserving (B := B) Tm ∧
      ¬ IsPositiveMap (B := B) Tm := by
  rcases B.cuntz_gen with ⟨s₁, s₂, h1, h2, hsum, _⟩
  let p : B.Alg := s₁ * star s₁
  let q : B.Alg := 1 - p
  let v : B.Alg := s₁ * star s₂
  have hp_star : star p = p := by dsimp only [p]; rw [star_mul, star_star]
  have hp_idem : p * p = p := by
    dsimp only [p]
    calc (s₁ * star s₁) * (s₁ * star s₁) = s₁ * (star s₁ * s₁) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h1, mul_one]
  have hq_eq : q = s₂ * star s₂ := by
    dsimp only [q, p]
    exact (eq_sub_of_add_eq' hsum).symm
  have hq_star : star q = q := by rw [hq_eq, star_mul, star_star]
  have hq_idem : q * q = q := by
    rw [hq_eq]
    calc (s₂ * star s₂) * (s₂ * star s₂) = s₂ * (star s₂ * s₂) * star s₂ := by simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [h2, mul_one]
  have hpq : p * q = 0 := by dsimp only [q]; rw [mul_sub, mul_one, hp_idem, sub_self]
  have hqp : q * p = 0 := by dsimp only [q]; rw [sub_mul, one_mul, hp_idem, sub_self]
  have h12 : star s₁ * s₂ = 0 := by
    have hsq : star (star s₁ * s₂) * (star s₁ * s₂) = 0 := by
      calc star (star s₁ * s₂) * (star s₁ * s₂)
          = star s₂ * p * s₂ := by dsimp only [p]; simp only [star_mul, star_star, mul_assoc]
        _ = star s₂ * (1 - s₂ * star s₂) * s₂ := by
            have : p = 1 - s₂ * star s₂ := eq_sub_of_add_eq hsum
            rw [this]
        _ = star s₂ * s₂ - (star s₂ * s₂) * (star s₂ * s₂) := by
            rw [mul_sub, sub_mul, mul_one]; simp only [mul_assoc]
        _ = 0 := by rw [h2, mul_one, sub_self]
    exact star_mul_self_eq_zero.mp hsq
  have h21 : star s₂ * s₁ = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star h12
  have hs1_norm : ‖s₁‖ = 1 := by
    have hsq : ‖s₁‖ * ‖s₁‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, h1, norm_one]
    nlinarith [norm_nonneg s₁]
  have hp_norm : ‖p‖ ≤ 1 := by
    dsimp only [p]
    calc ‖s₁ * star s₁‖ ≤ ‖s₁‖ * ‖star s₁‖ := norm_mul_le _ _
      _ = 1 := by rw [norm_star, hs1_norm, mul_one]
  have hp_ne0 : p ≠ 0 := by
    intro h0
    have h := congrArg (fun y : B.Alg ↦ star s₁ * y * s₁) h0
    dsimp only [p] at h
    have hL : star s₁ * (s₁ * star s₁) * s₁ = 1 := by
      calc star s₁ * (s₁ * star s₁) * s₁ = (star s₁ * s₁) * (star s₁ * s₁) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one]
    rw [hL, mul_zero, zero_mul] at h
    exact one_ne_zero h
  have hp_ne1 : p ≠ 1 := by
    intro h1p
    have hq0 : q = 0 := by dsimp only [q]; rw [h1p, sub_self]
    rw [hq_eq] at hq0
    have h := congrArg (fun y : B.Alg ↦ star s₂ * y * s₂) hq0
    have hL : star s₂ * (s₂ * star s₂) * s₂ = 1 := by
      calc star s₂ * (s₂ * star s₂) * s₂ = (star s₂ * s₂) * (star s₂ * s₂) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one]
    rw [hL, mul_zero, zero_mul] at h
    exact one_ne_zero h
  have hpv : p * v = v := by
    dsimp only [p, v]
    calc (s₁ * star s₁) * (s₁ * star s₂) = s₁ * (star s₁ * s₁) * star s₂ := by
          simp only [mul_assoc]
      _ = s₁ * star s₂ := by rw [h1, mul_one]
  have hvq : v * q = v := by
    rw [hq_eq]; dsimp only [v]
    calc (s₁ * star s₂) * (s₂ * star s₂) = s₁ * (star s₂ * s₂) * star s₂ := by
          simp only [mul_assoc]
      _ = s₁ * star s₂ := by rw [h2, mul_one]
  have hvp : v * p = 0 := by
    dsimp only [p, v]
    calc (s₁ * star s₂) * (s₁ * star s₁) = s₁ * (star s₂ * s₁) * star s₁ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hqv : q * v = 0 := by
    rw [hq_eq]; dsimp only [v]
    calc (s₂ * star s₂) * (s₁ * star s₂) = s₂ * (star s₂ * s₁) * star s₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  have hvstar_p : star v * p = star v := by
    simpa only [star_mul, hp_star] using congrArg star hpv
  have hvstar_q : star v * q = 0 := by
    simpa only [star_mul, hq_star, star_zero] using congrArg star hqv
  have hq_vstar : q * star v = star v := by
    simpa only [star_mul, hq_star] using congrArg star hvq
  have hp_vstar : p * star v = 0 := by
    simpa only [star_mul, hp_star, star_zero] using congrArg star hvp
  have hvvstar : v * star v = p := by
    dsimp only [v, p]
    rw [star_mul, star_star]
    calc s₁ * star s₂ * (s₂ * star s₁) = s₁ * (star s₂ * s₂) * star s₁ := by simp only [mul_assoc]
      _ = s₁ * star s₁ := by rw [h2, mul_one]
  have hvstarv : star v * v = q := by
    rw [hq_eq]; dsimp only [v]
    rw [star_mul, star_star]
    calc s₂ * star s₁ * (s₁ * star s₂) = s₂ * (star s₁ * s₁) * star s₂ := by simp only [mul_assoc]
      _ = s₂ * star s₂ := by rw [h1, mul_one]
  have hlam_split : ∀ d : ℝ,
      let lamP : ℂ := (Complex.I * (d : ℂ)) / ((d : ℂ) - Complex.I)
      let lamM : ℂ := (-Complex.I * (d : ℂ)) / ((d : ℂ) + Complex.I)
      Complex.exp lamP = ((Real.exp (-d / (d ^ 2 + 1)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((d ^ 2 / (d ^ 2 + 1) : ℝ) : ℂ)) ∧
      Complex.exp lamM = ((Real.exp (-d / (d ^ 2 + 1)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((d ^ 2 / (d ^ 2 + 1) : ℝ) : ℂ)) := fun d ↦ by
    dsimp only
    have hden_r : (0 : ℝ) < d ^ 2 + 1 := by positivity
    have hden_c : (d : ℂ) ^ 2 + 1 ≠ 0 := by
      exact_mod_cast ne_of_gt hden_r
    have hdm : (d : ℂ) - Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hdp : (d : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have h1 : (Complex.I * (d : ℂ)) / ((d : ℂ) - Complex.I) =
        ((-d / (d ^ 2 + 1) : ℝ) : ℂ) + Complex.I * ((d ^ 2 / (d ^ 2 + 1) : ℝ) : ℂ) := by
      rw [div_eq_iff hdm]
      push_cast
      field_simp [hden_c]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have h2 : (-Complex.I * (d : ℂ)) / ((d : ℂ) + Complex.I) =
        ((-d / (d ^ 2 + 1) : ℝ) : ℂ) + (-Complex.I * ((d ^ 2 / (d ^ 2 + 1) : ℝ) : ℂ)) := by
      rw [div_eq_iff hdp]
      push_cast
      field_simp [hden_c]
      ring_nf
      simp only [Complex.I_sq]
      ring
    refine ⟨?_, ?_⟩
    · rw [h1, Complex.exp_add, Complex.ofReal_exp]
    · rw [h2, Complex.exp_add, Complex.ofReal_exp]
  have hstar_expI : ∀ t : ℝ, star (Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (-Complex.I * (t : ℂ)) := fun t ↦ by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hTp_form := levySubordSemigroup_adOp_proj_formula B hp_idem hp_norm (c := c)
    (by rw [abs_of_pos (by linarith)]; exact hc)
  have hTm_form := levySubordSemigroup_adOp_proj_formula B hp_idem hp_norm (c := -c)
    (by rw [abs_neg, abs_of_pos (by linarith)]; exact hc)
  dsimp only at hTp_form hTm_form
  let Tp : B.Alg →L[ℂ] B.Alg :=
    levySubordSemigroup (B := B) ((c : ℂ) • (1 : B.Alg →L[ℂ] B.Alg))
      (adOp (B := B) (Complex.I • p))
  let Tm : B.Alg →L[ℂ] B.Alg :=
    levySubordSemigroup (B := B) (((-c : ℝ) : ℂ) • (1 : B.Alg →L[ℂ] B.Alg))
      (adOp (B := B) (Complex.I • p))
  let rp : ℝ := Real.exp (-c / (c ^ 2 + 1))
  let thp : ℝ := c ^ 2 / (c ^ 2 + 1)
  have hrp_pos : 0 < rp := Real.exp_pos _
  have hrp_lt1 : rp < 1 := by
    dsimp only [rp]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  let U : B.Alg := Complex.exp (Complex.I * (thp : ℂ)) • p + q
  have hU_star : star U = Complex.exp (-Complex.I * (thp : ℂ)) • p + q := by
    dsimp only [U]
    rw [star_add, star_smul, hp_star, hq_star, hstar_expI]
  have hUxU : ∀ x : B.Alg, U * x * star U =
      p * x * p + q * x * q +
        Complex.exp (Complex.I * (thp : ℂ)) • (p * x * q) +
        Complex.exp (-Complex.I * (thp : ℂ)) • (q * x * p) := fun x ↦ by
    dsimp only [U]; rw [hU_star]
    have he : Complex.exp (Complex.I * (thp : ℂ)) * Complex.exp (-Complex.I * (thp : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (thp : ℂ) + -Complex.I * (thp : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      mul_comm (Complex.exp (-Complex.I * (thp : ℂ))), he, one_smul]
    abel
  have hTp_kraus : ∀ x : B.Alg, Tp x =
      (((Real.sqrt rp : ℝ) : ℂ) • U) * x * star (((Real.sqrt rp : ℝ) : ℂ) • U) +
        (((Real.sqrt (1 - rp) : ℝ) : ℂ) • p) * x * star (((Real.sqrt (1 - rp) : ℝ) : ℂ) • p) +
        (((Real.sqrt (1 - rp) : ℝ) : ℂ) • q) * x * star (((Real.sqrt (1 - rp) : ℝ) : ℂ) • q) := by
    intro x
    have hsp := hlam_split c
    dsimp only at hsp
    have hTp_x : Tp x = p * x * p + q * x * q +
        ((rp : ℂ) * Complex.exp (Complex.I * (thp : ℂ))) • (p * x * q) +
        ((rp : ℂ) * Complex.exp (-Complex.I * (thp : ℂ))) • (q * x * p) := by
      simpa only [hsp.1, hsp.2] using hTp_form x
    have hsr : star ((Real.sqrt rp : ℝ) : ℂ) * ((Real.sqrt rp : ℝ) : ℂ) = (rp : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt hrp_pos)]
    have hs1r : star ((Real.sqrt (1 - rp) : ℝ) : ℂ) * ((Real.sqrt (1 - rp) : ℝ) : ℂ) =
        ((1 - rp : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by linarith)]
    simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hsr, hs1r, hp_star, hq_star,
      hUxU x]
    rw [hTp_x]
    simp only [smul_add, smul_smul]
    have hcomb : ∀ y : B.Alg, (rp : ℂ) • y + ((1 - rp : ℝ) : ℂ) • y = y := fun y ↦ by
      rw [← add_smul]
      have : (rp : ℂ) + ((1 - rp : ℝ) : ℂ) = 1 := by push_cast; ring
      rw [this, one_smul]
    calc p * x * p + q * x * q +
          ((rp : ℂ) * Complex.exp (Complex.I * (thp : ℂ))) • (p * x * q) +
          ((rp : ℂ) * Complex.exp (-Complex.I * (thp : ℂ))) • (q * x * p)
        = ((rp : ℂ) • (p * x * p) + ((1 - rp : ℝ) : ℂ) • (p * x * p)) +
          ((rp : ℂ) • (q * x * q) + ((1 - rp : ℝ) : ℂ) • (q * x * q)) +
          ((rp : ℂ) * Complex.exp (Complex.I * (thp : ℂ))) • (p * x * q) +
          ((rp : ℂ) * Complex.exp (-Complex.I * (thp : ℂ))) • (q * x * p) := by
            rw [hcomb (p * x * p), hcomb (q * x * q)]
      _ = _ := by abel
  have hTp1 : Tp 1 = 1 := by
    have h := hTp_form 1
    change Tp 1 = p * 1 * p + q * 1 * q + _ • (p * 1 * q) + _ • (q * 1 * p) at h
    simp only [mul_one, hp_idem, hq_idem, hpq, hqp, smul_zero, add_zero] at h
    have h1pq : p + q = 1 := by dsimp only [q]; abel
    rw [h1pq] at h
    exact h
  have hTp_star : IsStarPreserving (B := B) Tp := fun x ↦ by
    rw [hTp_kraus (star x), hTp_kraus x]
    simp only [star_add, star_mul, star_star, mul_assoc]
  have hTp_cp : ∃ (K : B.Alg) (α : B.Alg →⋆ₐ[ℂ] B.Alg), Tp = stinespringOp (B := B) K α := by
    let K1 : B.Alg := ((Real.sqrt rp : ℝ) : ℂ) • U
    let K2 : B.Alg := ((Real.sqrt (1 - rp) : ℝ) : ℂ) • p
    let K3 : B.Alg := ((Real.sqrt (1 - rp) : ℝ) : ℂ) • q
    have hTp_eq : Tp =
        ((leftMulCLM (B := B) K1).comp (rightMulCLM (B := B) (star K1))) +
        ((leftMulCLM (B := B) K2).comp (rightMulCLM (B := B) (star K2))) +
        ((leftMulCLM (B := B) K3).comp (rightMulCLM (B := B) (star K3))) := by
      ext x
      rw [hTp_kraus x]
      change K1 * x * star K1 + K2 * x * star K2 + K3 * x * star K3 =
        K1 * (x * star K1) + K2 * (x * star K2) + K3 * (x * star K3)
      simp only [mul_assoc]
    rw [hTp_eq]
    exact stinespring_add (B := B) _ _
      (stinespring_add (B := B) _ _
        (stinespring_conj_right (B := B) K1) (stinespring_conj_right (B := B) K2))
      (stinespring_conj_right (B := B) K3)
  have hTp_pos : IsPositiveMap (B := B) Tp := by
    rcases hTp_cp with ⟨K, α, hKα⟩
    rw [hKα]
    exact stinespringOp_positive (B := B) K α
  have hTp_not_mul : ¬ IsMultiplicativeMap (B := B) Tp := by
    intro hmul
    have hsp := hlam_split c
    dsimp only at hsp
    have hTv : Tp v = ((rp : ℂ) * Complex.exp (Complex.I * (thp : ℂ))) • v := by
      have h := hTp_form v
      change Tp v = p * v * p + q * v * q + _ • (p * v * q) + _ • (q * v * p) at h
      simp only [hpv, hvp, hqv, hvq, zero_mul, smul_zero, zero_add, add_zero] at h
      rw [hsp.1] at h
      exact h
    have hTvstar : Tp (star v) = ((rp : ℂ) * Complex.exp (-Complex.I * (thp : ℂ))) • star v := by
      have h := hTp_form (star v)
      change Tp (star v) = p * star v * p + q * star v * q +
        _ • (p * star v * q) + _ • (q * star v * p) at h
      simp only [hp_vstar, hq_vstar, hvstar_q, hvstar_p, zero_mul, smul_zero, zero_add,
        add_zero] at h
      rw [hsp.2] at h
      exact h
    have hTp_p : Tp p = p := by
      have h := hTp_form p
      change Tp p = p * p * p + q * p * q + _ • (p * p * q) + _ • (q * p * p) at h
      simp only [hp_idem, hpq, hqp, zero_mul, smul_zero, add_zero] at h
      exact h
    have hvv : Tp (v * star v) = Tp v * Tp (star v) :=
      congrArg (fun T : B.Alg →L[ℂ] B.Alg ↦ T (star v)) (hmul v)
    rw [hvvstar, hTp_p, hTv, hTvstar, smul_mul_smul_comm, hvvstar] at hvv
    have he : ((rp : ℂ) * Complex.exp (Complex.I * (thp : ℂ))) *
        ((rp : ℂ) * Complex.exp (-Complex.I * (thp : ℂ))) = ((rp * rp : ℝ) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (thp : ℂ)) * Complex.exp (-Complex.I * (thp : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have : Complex.I * (thp : ℂ) + -Complex.I * (thp : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      calc ((rp : ℂ) * Complex.exp (Complex.I * (thp : ℂ))) *
            ((rp : ℂ) * Complex.exp (-Complex.I * (thp : ℂ)))
          = ((rp : ℂ) * (rp : ℂ)) *
              (Complex.exp (Complex.I * (thp : ℂ)) * Complex.exp (-Complex.I * (thp : ℂ))) := by
                ring
        _ = ((rp * rp : ℝ) : ℂ) := by rw [h1, mul_one]; push_cast; ring
    rw [he] at hvv
    have hdiff : ((1 - rp * rp : ℝ) : ℂ) • p = 0 := by
      rw [show ((1 - rp * rp : ℝ) : ℂ) = (1 : ℂ) - ((rp * rp : ℝ) : ℂ) by push_cast; ring,
        sub_smul, one_smul, ← hvv, sub_self]
    have hcoeff_ne : ((1 - rp * rp : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      nlinarith
    exact hp_ne0 ((smul_eq_zero.mp hdiff).resolve_left hcoeff_ne)
  have hTm1 : Tm 1 = 1 := by
    have h := hTm_form 1
    change Tm 1 = p * 1 * p + q * 1 * q + _ • (p * 1 * q) + _ • (q * 1 * p) at h
    simp only [mul_one, hp_idem, hq_idem, hpq, hqp, smul_zero, add_zero] at h
    have h1pq : p + q = 1 := by dsimp only [q]; abel
    rw [h1pq] at h
    exact h
  have hTm_star : IsStarPreserving (B := B) Tm := fun x ↦ by
    have hsm := hlam_split (-c)
    dsimp only at hsm
    have hL := hTm_form (star x)
    have hR := hTm_form x
    change Tm (star x) = p * star x * p + q * star x * q +
      _ • (p * star x * q) + _ • (q * star x * p) at hL
    change Tm x = p * x * p + q * x * q + _ • (p * x * q) + _ • (q * x * p) at hR
    rw [hL, hR, hsm.1, hsm.2]
    simp only [star_add, star_smul, star_mul, hp_star, hq_star, Complex.star_def,
      Complex.conj_ofReal, mul_assoc]
    have h1 : star (Complex.exp (Complex.I * (((-c) ^ 2 / ((-c) ^ 2 + 1) : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * (((-c) ^ 2 / ((-c) ^ 2 + 1) : ℝ) : ℂ)) := hstar_expI _
    have h2 : star (Complex.exp (-Complex.I * (((-c) ^ 2 / ((-c) ^ 2 + 1) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (((-c) ^ 2 / ((-c) ^ 2 + 1) : ℝ) : ℂ)) := by
      have h := congrArg star h1
      simpa only [star_star] using h.symm
    rw [Complex.star_def] at h1 h2
    rw [h1, h2, mul_comm (Complex.exp (-Complex.I * _)), mul_comm (Complex.exp (Complex.I * _))]
    abel
  have hTm_not_pos : ¬ IsPositiveMap (B := B) Tm := by
    intro hpos
    have hsm := hlam_split (-c)
    dsimp only at hsm
    let rm : ℝ := Real.exp (-(-c) / ((-c) ^ 2 + 1))
    let thm : ℝ := (-c) ^ 2 / ((-c) ^ 2 + 1)
    have hrm_gt1 : 1 < rm := by
      dsimp only [rm]
      rw [Real.one_lt_exp_iff]
      exact div_pos (by linarith) (by positivity)
    let y : B.Alg := star (p + v) * (p + v)
    have hy_nonneg : (0 : B.Alg) ≤ y := star_mul_self_nonneg (p + v)
    have hy_eq : y = 1 + v + star v := by
      dsimp only [y]
      rw [star_add, hp_star, add_mul, mul_add, mul_add, hp_idem, hpv, hvstar_p, hvstarv]
      have h1pq : p + q = 1 := by dsimp only [q]; abel
      calc p + v + (star v + q) = (p + q) + v + star v := by abel
        _ = 1 + v + star v := by rw [h1pq]
    have hTmv : Tm v = ((rm : ℂ) * Complex.exp (Complex.I * (thm : ℂ))) • v := by
      have h := hTm_form v
      change Tm v = p * v * p + q * v * q + _ • (p * v * q) + _ • (q * v * p) at h
      simp only [hpv, hvp, hqv, hvq, zero_mul, smul_zero, zero_add, add_zero] at h
      rw [hsm.1] at h
      exact h
    have hTmvstar : Tm (star v) = ((rm : ℂ) * Complex.exp (-Complex.I * (thm : ℂ))) • star v := by
      have h := hTm_form (star v)
      change Tm (star v) = p * star v * p + q * star v * q +
        _ • (p * star v * q) + _ • (q * star v * p) at h
      simp only [hp_vstar, hq_vstar, hvstar_q, hvstar_p, zero_mul, smul_zero, zero_add,
        add_zero] at h
      rw [hsm.2] at h
      exact h
    have hTmy : Tm y = 1 + ((rm : ℂ) * Complex.exp (Complex.I * (thm : ℂ))) • v +
        ((rm : ℂ) * Complex.exp (-Complex.I * (thm : ℂ))) • star v := by
      rw [hy_eq, map_add, map_add, hTm1, hTmv, hTmvstar]
    let z : B.Alg := p - Complex.exp (-Complex.I * (thm : ℂ)) • star v
    have hz_star : star z = p - Complex.exp (Complex.I * (thm : ℂ)) • v := by
      dsimp only [z]
      rw [star_sub, hp_star, star_smul, star_star]
      have h1 := congrArg star (hstar_expI thm)
      rw [star_star] at h1
      rw [h1]
    have hprod : star z * Tm y * z = ((2 * (1 - rm) : ℝ) : ℂ) • p := by
      have he1 : Complex.exp (Complex.I * (thm : ℂ)) *
          Complex.exp (-Complex.I * (thm : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have : Complex.I * (thm : ℂ) + -Complex.I * (thm : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      have he2 : Complex.exp (-Complex.I * (thm : ℂ)) *
          Complex.exp (Complex.I * (thm : ℂ)) = 1 := by
        rw [mul_comm]; exact he1
      rw [hTmy, hz_star]
      dsimp only [z]
      have h1z : (p - Complex.exp (Complex.I * (thm : ℂ)) • v) *
          (p - Complex.exp (-Complex.I * (thm : ℂ)) • star v) = (2 : ℂ) • p := by
        rw [sub_mul, mul_sub, mul_sub, hp_idem, mul_smul_comm, hp_vstar, smul_zero, sub_zero,
          smul_mul_assoc, hvp, smul_zero, zero_sub, smul_mul_smul_comm, he1, one_smul, hvvstar,
          sub_neg_eq_add, two_smul]
      have hvz : (p - Complex.exp (Complex.I * (thm : ℂ)) • v) * v *
          (p - Complex.exp (-Complex.I * (thm : ℂ)) • star v) =
          (-Complex.exp (-Complex.I * (thm : ℂ))) • p := by
        rw [sub_mul, hpv, smul_mul_assoc]
        have hvv0 : v * v = 0 := by
          dsimp only [v]
          calc s₁ * star s₂ * (s₁ * star s₂) = s₁ * (star s₂ * s₁) * star s₂ := by
                simp only [mul_assoc]
            _ = 0 := by rw [h21, mul_zero, zero_mul]
        rw [hvv0, smul_zero, sub_zero, mul_sub, hvp, zero_sub, mul_smul_comm, hvvstar, neg_smul]
      have hvsz : (p - Complex.exp (Complex.I * (thm : ℂ)) • v) * star v *
          (p - Complex.exp (-Complex.I * (thm : ℂ)) • star v) =
          (-Complex.exp (Complex.I * (thm : ℂ))) • p := by
        rw [sub_mul, hp_vstar, zero_sub, smul_mul_assoc, hvvstar, neg_mul, smul_mul_assoc,
          mul_sub, hp_idem, mul_smul_comm, hp_vstar, smul_zero, sub_zero, neg_smul]
      calc (p - Complex.exp (Complex.I * (thm : ℂ)) • v) *
            (1 + ((rm : ℂ) * Complex.exp (Complex.I * (thm : ℂ))) • v +
              ((rm : ℂ) * Complex.exp (-Complex.I * (thm : ℂ))) • star v) *
            (p - Complex.exp (-Complex.I * (thm : ℂ)) • star v)
          = (p - Complex.exp (Complex.I * (thm : ℂ)) • v) *
              (p - Complex.exp (-Complex.I * (thm : ℂ)) • star v) +
            ((rm : ℂ) * Complex.exp (Complex.I * (thm : ℂ))) •
              ((p - Complex.exp (Complex.I * (thm : ℂ)) • v) * v *
                (p - Complex.exp (-Complex.I * (thm : ℂ)) • star v)) +
            ((rm : ℂ) * Complex.exp (-Complex.I * (thm : ℂ))) •
              ((p - Complex.exp (Complex.I * (thm : ℂ)) • v) * star v *
                (p - Complex.exp (-Complex.I * (thm : ℂ)) • star v)) := by
            simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc]
        _ = (2 : ℂ) • p +
            (((rm : ℂ) * Complex.exp (Complex.I * (thm : ℂ))) *
              (-Complex.exp (-Complex.I * (thm : ℂ)))) • p +
            (((rm : ℂ) * Complex.exp (-Complex.I * (thm : ℂ))) *
              (-Complex.exp (Complex.I * (thm : ℂ)))) • p := by
            rw [h1z, hvz, hvsz, smul_smul, smul_smul]
        _ = ((2 * (1 - rm) : ℝ) : ℂ) • p := by
            rw [← add_smul, ← add_smul]
            congr 1
            have ha : ((rm : ℂ) * Complex.exp (Complex.I * (thm : ℂ))) *
                (-Complex.exp (-Complex.I * (thm : ℂ))) = -(rm : ℂ) := by
              calc ((rm : ℂ) * Complex.exp (Complex.I * (thm : ℂ))) *
                    (-Complex.exp (-Complex.I * (thm : ℂ)))
                  = -(rm : ℂ) * (Complex.exp (Complex.I * (thm : ℂ)) *
                      Complex.exp (-Complex.I * (thm : ℂ))) := by ring
                _ = -(rm : ℂ) := by rw [he1, mul_one]
            have hb : ((rm : ℂ) * Complex.exp (-Complex.I * (thm : ℂ))) *
                (-Complex.exp (Complex.I * (thm : ℂ))) = -(rm : ℂ) := by
              calc ((rm : ℂ) * Complex.exp (-Complex.I * (thm : ℂ))) *
                    (-Complex.exp (Complex.I * (thm : ℂ)))
                  = -(rm : ℂ) * (Complex.exp (-Complex.I * (thm : ℂ)) *
                      Complex.exp (Complex.I * (thm : ℂ))) := by ring
                _ = -(rm : ℂ) := by rw [he2, mul_one]
            rw [ha, hb]
            push_cast
            ring
    have hTmy_nonneg : (0 : B.Alg) ≤ Tm y := hpos y hy_nonneg
    have hconj_nonneg : (0 : B.Alg) ≤ star z * Tm y * z := by
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hTmy_nonneg
      rcases hTmy_nonneg with ⟨a, ha⟩
      rw [ha]
      have : star z * (star a * a) * z = star (a * z) * (a * z) := by
        simp only [star_mul, mul_assoc]
      rw [this]
      exact star_mul_self_nonneg _
    rw [hprod] at hconj_nonneg
    have hpos_p : (0 : B.Alg) ≤ p := by
      dsimp only [p]
      simpa only [star_star] using star_mul_self_nonneg (star s₁)
    have hneg_nonneg : (0 : B.Alg) ≤ -(((2 * (1 - rm) : ℝ) : ℂ) • p) := by
      have heq : -(((2 * (1 - rm) : ℝ) : ℂ) • p) = (2 * (rm - 1) : ℝ) • p := by
        rw [← neg_smul, ← Complex.coe_smul]
        congr 1
        push_cast
        ring
      rw [heq]
      exact smul_nonneg (by linarith) hpos_p
    have hle0 : ((2 * (1 - rm) : ℝ) : ℂ) • p ≤ 0 := neg_nonneg.mp hneg_nonneg
    have hzero : ((2 * (1 - rm) : ℝ) : ℂ) • p = 0 := le_antisymm hle0 hconj_nonneg
    have hcoeff_ne : ((2 * (1 - rm) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    exact hp_ne0 ((smul_eq_zero.mp hzero).resolve_left hcoeff_ne)
  exact ⟨p, hp_star, hp_idem, hp_ne0, hp_ne1, hTp1, hTp_star, hTp_pos, hTp_cp, hTp_not_mul,
    hTm1, hTm_star, hTm_not_pos⟩

end BoundedSystem
