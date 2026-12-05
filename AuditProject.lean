import BoundedSystem
import Lean

open Lean Meta

/-- Concrete model and counterexample modules allowed to reference `ℓ²` / `Matrix` witness
constructors. -/
def witnessModules : NameSet :=
  { `BoundedSystem.CuntzModel, `BoundedSystem.AxiomNecessity }

/-- Structural `O₂` C⋆-rigidity engine imported by `System.lean` before `BoundedSystem` is
defined. Only `Prop`-valued theorems may be exported from here. -/
def cuntzEngineModules : NameSet :=
  { `BoundedSystem.CuntzRigidity }

/-- Library root namespaces exempt from project-module checks. -/
def libraryRoots : NameSet :=
  { `Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
    `ImportGraph, `LeanSearchClient, `Cli }

/-- Foundational axioms considered acceptable. -/
def standardAxioms : NameSet :=
  { ``propext, ``Quot.sound, ``Classical.choice }

/-- Whitelist of impossibility theorems that quantify over arbitrary external `Type*`. -/
def allowedExternalTypeTheorems : NameSet :=
  { ``BoundedSystem.not_nonempty_starAlgEquiv_prod }

/-- Typeclasses allowed in theorem hypotheses and predicate bodies (`OfNat` is gated to `{0, 1}`
by `evalPureNum?`; `HPow`, `Pow`, `NatCast`, `HDiv`, `Inv` are excluded). -/
def allowedHypClasses : NameSet :=
  { `Add, `AddCommGroup, `AddCommMonoid, `AddGroup, `AddGroupWithOne, `AddMonoidWithOne, `Algebra,
    `BoundedOrder, `CStarAlgebra, `CStarRing, `CommCStarAlgebra, `CommSemiring, `CompleteLattice,
    `DFunLike, `DenselyNormedField, `Distrib, `DivInvMonoid, `HAdd, `HMul, `HSMul, `HSub, `Insert,
    `InvolutiveStar, `IsClosed, `IsSemitopologicalRing, `LE, `LT, `Lattice, `Membership, `Module,
    `Monoid, `Mul, `MulZeroClass, `Neg, `NegZeroClass, `NonAssocRing, `NonAssocSemiring,
    `NonUnitalCStarAlgebra, `NonUnitalCommCStarAlgebra, `NonUnitalCommRing,
    `NonUnitalNonAssocCommRing, `NonUnitalNonAssocSemiring, `NonUnitalNormedRing, `NonUnitalRing,
    `NonUnitalSeminormedCommRing, `NonUnitalSeminormedRing, `NonUnitalSemiring, `Nontrivial,
    `NontriviallyNormedField, `Norm, `NormedAlgebra, `NormedField, `NormedRing, `NormedSpace,
    `OfNat, `One, `OrderTop, `PartialOrder, `Preorder, `PseudoMetricSpace, `Ring, `Semifield,
    `SemilatticeSup, `SeminormedAddCommGroup, `SeminormedCommRing, `SeminormedRing, `Semiring,
    `SetLike, `Singleton, `Star, `StarAddMonoid, `StarModule, `StarOrderedRing, `StarRing, `Sub,
    `SubNegMonoid, `SubNegZeroMonoid, `SubtractionCommMonoid, `Top, `UniformSpace, `Zero }

/-- Constants allowed in theorem hypotheses and predicate bodies. -/
def allowedHypConstants : NameSet :=
  { `And, `BoundedSystem, `BoundedSystem.Alg, `Commute, `Complex, `Complex.I, `Complex.ofReal,
    `Complex.re, `ContinuousLinearMap, `ContinuousLinearMap.funLike, `Eq, `Iff, `IsSelfAdjoint,
    `LinearMap, `LinearMap.instFunLike, `Ne, `Not, `PositiveLinearMap, `PositiveLinearMap.GNS,
    `PositiveLinearMap.PreGNS, `PositiveLinearMap.instFunLike, `Real, `RingHom.id, `Set,
    `StarAlgEquiv, `StarAlgEquiv.instFunLike, `StarAlgEquiv.toStarAlgHom, `StarAlgHom,
    `StarAlgHom.instFunLike, `StarAlgebra.adjoin, `StarSubalgebra,
    `StarSubalgebra.topologicalClosure, `StrongDual, `Submodule }

/-- Extra typeclasses allowed in data definition bodies and return types. -/
def allowedDefClassesExtra : NameSet :=
  { `AddCommMagma, `AddCommSemigroup, `AddZero, `AddZeroClass, `CompleteLinearOrder,
    `ConditionallyCompleteLinearOrder, `ConditionallyCompleteLinearOrderBot,
    `ConditionallyCompletePartialOrder, `ConditionallyCompletePartialOrderSup, `DistribSMul,
    `DivisionRing, `EquivLike, `Field, `HDiv, `InnerProductSpace, `Inv, `IsStarNormal,
    `IsTopologicalDivisionRing, `IsTopologicalRing, `MetricSpace, `MonoidWithZero, `MulOne,
    `MulOneClass, `MulZeroOneClass, `NonUnitalIsometricContinuousFunctionalCalculus,
    `NormedAddCommGroup, `NormedDivisionRing, `RCLike, `SMul, `SMulZeroClass, `TopologicalSpace }

/-- Extra typeclasses allowed in theorem conclusions and `∃` bodies. -/
def allowedConclClassesExtra : NameSet :=
  { `Bot, `CommMonoid, `CommRing, `ConditionallyCompleteLattice, `DistribMulAction, `HasSubset,
    `Inf, `Inner, `Inter, `IsEmpty, `IsTopologicalAddGroup, `Max, `Min, `Module.Finite, `MulAction,
    `OrderBot, `Semigroup, `SemigroupAction, `SemilatticeInf, `Sup }

/-- Constants allowed in data definition bodies and return types. -/
def allowedDefConstants : NameSet :=
  { `AddHom.mk, `AddSubmonoid.mk, `AddSubsemigroup.mk, `AlgHom.mk, `AlgHom.toLinearMap, `And,
    `BoundedSystem, `BoundedSystem.Alg, `Complex, `Complex.I, `Complex.ofReal, `Complex.re,
    `ContinuousLinearMap, `ContinuousLinearMap.comp, `ContinuousLinearMap.completion,
    `ContinuousLinearMap.flip, `ContinuousLinearMap.funLike, `ContinuousLinearMap.mul,
    `ContinuousLinearMap.toLinearMap, `ENNReal, `ENNReal.ofReal, `Eq, `Equiv.mk,
    `EquivLike.toFunLike, `Exists, `IsSelfAdjoint, `LinearEquiv, `LinearEquiv.mk,
    `LinearEquiv.toLinearMap, `LinearIsometry, `LinearIsometry.mk,
    `LinearIsometry.toContinuousLinearMap, `LinearIsometryEquiv, `LinearIsometryEquiv.mk,
    `LinearMap, `LinearMap.comp, `LinearMap.instFunLike, `LinearMap.mk, `LinearMap.mkContinuous,
    `MonoidHom.mk, `NormedSpace.exp, `OneHom.mk, `PositiveLinearMap, `PositiveLinearMap.GNS,
    `PositiveLinearMap.PreGNS, `PositiveLinearMap.gnsStarAlgHom, `PositiveLinearMap.instFunLike,
    `PositiveLinearMap.mk, `PositiveLinearMap.ofPreGNS, `PositiveLinearMap.toLinearMap,
    `PositiveLinearMap.toPreGNS, `Real, `Real.log, `Real.sqrt, `Ring.inverse, `RingEquiv.mk,
    `RingHom.id, `RingHom.mk, `Set, `Set.centralizer, `Set.ofPred, `StarAlgEquiv,
    `StarAlgEquiv.instFunLike, `StarAlgEquiv.mk, `StarAlgEquiv.symm, `StarAlgEquiv.toStarAlgHom,
    `StarAlgHom, `StarAlgHom.instFunLike, `StarAlgHom.mk, `StarAlgHom.toAlgHom, `StarRingEquiv.mk,
    `StarSubalgebra, `StarSubalgebra.mk, `StrongDual, `Subalgebra.mk, `Submodule, `Submodule.mk,
    `Submonoid.mk, `Subsemigroup.mk, `Subsemiring.mk, `UniformSpace.Completion,
    `UniformSpace.Completion.coe', `cfc, `iSup }

/-- Extra constants allowed in theorem conclusions, `∃` bodies, and `let` bindings. -/
def allowedConclConstantsExtra : NameSet :=
  { `Complex.im, `Continuous, `DenseRange, `Eq.ndrec, `ExistsUnique, `False, `FiniteDimensional,
    `Function.Injective, `Function.Surjective, `LinearIsometry.instFunLike, `Monotone,
    `Nonempty, `Or, `Set.image, `StarAlgEquiv.refl, `StarAlgEquiv.trans, `StarAlgHom.comp,
    `StarAlgHom.id, `StarAlgebra.elemental, `StarSubalgebra.map, `True, `abs, `spectrum }

private def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?

private def isProjectModule (m : Name) : Bool :=
  !libraryRoots.contains m.getRoot && m != `AuditProject

private def isProjectConst (env : Environment) (c : Name) : Bool :=
  (moduleOf env c).any isProjectModule

private def isSystemField (env : Environment) (c : Name) : Bool :=
  (getStructureFields env `BoundedSystem).any fun f => `BoundedSystem ++ f == c

private def isSystemMember (env : Environment) (c : Name) : MetaM Bool := do
  if c == `BoundedSystem then return true
  unless (`BoundedSystem).isPrefixOf c && moduleOf env c == moduleOf env `BoundedSystem do
    return false
  if c == `BoundedSystem.mk || c == `BoundedSystem.rec || isSystemField env c then return true
  return isAuxRecursor env c || isNoConfusion env c || (← findDeclarationRanges? c).isNone

private def isCompilerAux (env : Environment) (c : Name) : MetaM Bool := do
  if (← findDeclarationRanges? c).isSome then return false
  let user := (privateToUserName? c).getD c
  let s := user.toString
  if s.endsWith ".eq_1" || s.endsWith ".eq_def" then return true
  unless user.isInternalDetail || s.endsWith ".splitter" do return false
  let mut p := user.getPrefix
  while !p.isAnonymous do
    for q in [p, mkPrivateNameCore ((moduleOf env c).getD .anonymous) p] do
      if moduleOf env q == moduleOf env c && (← findDeclarationRanges? q).isSome then return true
    p := p.getPrefix
  return false

private partial def sourceModules (dir : System.FilePath) (pre : Name) : IO (Array Name) := do
  let mut out := #[]
  for entry in ← dir.readDir do
    if entry.fileName.startsWith "." then continue
    if ← entry.path.isDir then
      out := out ++ (← sourceModules entry.path (.str pre entry.fileName))
    else if entry.path.extension == some "lean" then
      out := out.push (.str pre (entry.path.fileStem.getD ""))
  return out

private def dependsOnAny (e : Expr) (ids : Array FVarId) : Bool :=
  ids.any fun id => e.containsFVar id

private def isAlgOf (ty : Expr) (sIds : Array FVarId) : Bool :=
  let ty := ty.consumeMData
  ty.isAppOfArity `BoundedSystem.Alg 1 && ty.appArg!.isFVar &&
    sIds.contains ty.appArg!.fvarId!

private def isIntrinsicObsType (ty : Expr) (sIds : Array FVarId) : Bool :=
  let ty := ty.consumeMData
  let args := ty.getAppArgs
  let isObsSpace (e : Expr) : Bool :=
    isAlgOf e sIds ||
      ((e.isAppOf `PositiveLinearMap.GNS || e.isAppOf `PositiveLinearMap.PreGNS) &&
        e.getAppArgs.size >= 1 && isAlgOf e.getAppArgs[0]! sIds)
  if isAlgOf ty sIds then true
  else if ty.isAppOf `ContinuousLinearMap then
    -- `ContinuousLinearMap` args: R, S, [Semiring R], [Semiring S], σ, M₁, ..., M₂, ...
    args.size >= 10 && isObsSpace args[5]! &&
      (isObsSpace args[9]! || args[9]!.isConstOf `Complex)
  else if ty.isAppOf `PositiveLinearMap || ty.isAppOf `StarAlgHom then
    -- args: R, A, B, ...
    args.size >= 3 && isAlgOf args[1]! sIds &&
      (isAlgOf args[2]! sIds || args[2]!.isConstOf `Complex)
  else if ty.isAppOf `StarAlgEquiv then
    -- args: R, A, B, ...
    args.size >= 3 && isAlgOf args[1]! sIds && isAlgOf args[2]! sIds
  else if ty.isAppOf `Set then
    args.size >= 1 && isAlgOf args[0]! sIds
  else if ty.isAppOf `StarSubalgebra || ty.isAppOf `Submodule then
    -- args: R, A, ...
    args.size >= 2 && isAlgOf args[1]! sIds
  else if ty.isAppOf `StrongDual then
    -- `StrongDual 𝕜 E` args: 𝕜, [Semiring 𝕜], [TopologicalSpace 𝕜], E, ...
    args.size >= 4 && isAlgOf args[3]! sIds
  else if ty.isAppOf `PositiveLinearMap.GNS || ty.isAppOf `PositiveLinearMap.PreGNS then
    args.size >= 1 && isAlgOf args[0]! sIds
  else
    false

private def classifyConst (env : Environment) (c : Name) : MetaM (String × Option Name) := do
  if isClass env c then
    return ("class", some c)
  if let some projInfo := env.getProjectionFnInfo? c then
    if isClass env projInfo.ctorName.getPrefix then
      return ("classProj", some projInfo.ctorName.getPrefix)
  match env.find? c with
  | none => return ("other", none)
  | some info =>
    if ← isProp info.type then
      return ("proof", none)
    let targetHead ← forallTelescope info.type fun _ body => pure body.getAppFn.constName?
    if let some th := targetHead then
      if isClass env th then
        return ("instance", some th)
    return ("other", none)

private def inspectConsts (env : Environment) (okClasses okConsts : NameSet) (e : Expr) :
    MetaM (List Name) := do
  let mut bad : Array Name := #[]
  for c in e.getUsedConstants do
    if isProjectConst env c then
      let mod? := moduleOf env c
      if mod?.any witnessModules.contains then
        bad := bad.push c
      else if mod?.any cuntzEngineModules.contains then
        let (kind, _) ← classifyConst env c
        if kind != "proof" then
          bad := bad.push c
      continue
    let (kind, cls?) ← classifyConst env c
    match kind, cls? with
    | "proof", _ => pure ()
    | "class", some cl | "classProj", some cl | "instance", some cl =>
      if !okClasses.contains cl then bad := bad.push cl
    | _, _ =>
      if !okConsts.contains c then bad := bad.push c
  pure bad.toList.eraseDups

/-- Split logical connectives (`∧`, `∨`, `↔`, `¬`, non-dependent `→`) into atomic propositions so
system-only hypotheses cannot hide behind wrappers like `x = x → P B`. -/
private partial def splitHypAtoms (e : Expr) : MetaM (List Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
    return (← splitHypAtoms (e.getArg! 0)) ++ (← splitHypAtoms (e.getArg! 1))
  else if e.isAppOfArity ``Not 1 then
    splitHypAtoms (e.getArg! 0)
  else if let .forallE _ dom body _ := e then
    if !body.hasLooseBVars && (← isProp dom) && (← isProp body) then
      return (← splitHypAtoms dom) ++ (← splitHypAtoms body)
    else
      return [e]
  else
    return [e]

/-- Recognizes closed numeric expressions built from `0`, `1`, raw `Nat` literals, and arithmetic
operations. Returns `some (true, s)` for `0`, `1`, `-1` (and casts), and `some (false, s)` for
any other closed numeric constant (`2`, `1 + 1`, `(1 + 1)⁻¹`, etc.). -/
private partial def evalPureNum? (e : Expr) : Option (Bool × String) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Zero.zero 2 then
    some (true, "0")
  else if e.isAppOfArity ``One.one 2 then
    some (true, "1")
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    match (e.getArg! 1).consumeMData with
    | .lit (.natVal 0) => some (true, "0")
    | .lit (.natVal 1) => some (true, "1")
    | .lit (.natVal n) => some (false, toString n)
    | _ => none
  else if let .lit (.natVal n) := e then
    if n >= 2 then some (false, toString n) else some (true, toString n)
  else if e.isAppOfArity ``Neg.neg 3 then
    (evalPureNum? (e.getArg! 2)).map fun (ok, s) => (ok, s!"-{s}")
  else if e.isAppOfArity ``Complex.ofReal 1 then
    evalPureNum? (e.getArg! 0)
  else if e.isAppOfArity ``Nat.cast 3 then
    evalPureNum? (e.getArg! 2)
  else if e.isAppOfArity ``Inv.inv 3 then
    (evalPureNum? (e.getArg! 2)).map fun (ok, s) => (ok, s!"{s}⁻¹")
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    match evalPureNum? (e.getArg! 4), evalPureNum? (e.getArg! 5) with
    | some (_, a), some (_, b) => some (false, s!"({a} + {b})")
    | _, _ => none
  else if e.isAppOfArity ``Add.add 4 then
    match evalPureNum? (e.getArg! 2), evalPureNum? (e.getArg! 3) with
    | some (_, a), some (_, b) => some (false, s!"({a} + {b})")
    | _, _ => none
  else if e.isAppOfArity ``HSub.hSub 6 then
    match evalPureNum? (e.getArg! 4), evalPureNum? (e.getArg! 5) with
    | some (_, a), some (_, b) => some (false, s!"({a} - {b})")
    | _, _ => none
  else if e.isAppOfArity ``Sub.sub 4 then
    match evalPureNum? (e.getArg! 2), evalPureNum? (e.getArg! 3) with
    | some (_, a), some (_, b) => some (false, s!"({a} - {b})")
    | _, _ => none
  else if e.isAppOfArity ``HMul.hMul 6 then
    match evalPureNum? (e.getArg! 4), evalPureNum? (e.getArg! 5) with
    | some (_, a), some (_, b) => some (false, s!"({a} * {b})")
    | _, _ => none
  else if e.isAppOfArity ``Mul.mul 4 then
    match evalPureNum? (e.getArg! 2), evalPureNum? (e.getArg! 3) with
    | some (_, a), some (_, b) => some (false, s!"({a} * {b})")
    | _, _ => none
  else if e.isAppOfArity ``HDiv.hDiv 6 then
    match evalPureNum? (e.getArg! 4), evalPureNum? (e.getArg! 5) with
    | some (_, a), some (_, b) => some (false, s!"({a} / {b})")
    | _, _ => none
  else if e.isAppOfArity ``Div.div 4 then
    match evalPureNum? (e.getArg! 2), evalPureNum? (e.getArg! 3) with
    | some (_, a), some (_, b) => some (false, s!"({a} / {b})")
    | _, _ => none
  else if e.isAppOfArity ``HPow.hPow 6 then
    match evalPureNum? (e.getArg! 4), evalPureNum? (e.getArg! 5) with
    | some (_, a), some (_, b) => some (false, s!"({a} ^ {b})")
    | _, _ => none
  else
    none

private def isZeroAtom (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``Zero.zero 2 ||
  (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).consumeMData == .lit (.natVal 0))

private def isOneAtom (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``One.one 2 ||
  (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).consumeMData == .lit (.natVal 1))

private def isAlgOpRoot (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Add.add 4 ||
  e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Sub.sub 4 ||
  e.isAppOfArity ``Neg.neg 3 ||
  e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Mul.mul 4 ||
  e.isAppOfArity ``HSMul.hSMul 6 || e.isAppOfArity ``SMul.smul 4

/-- Normalizes `star (star x) = x` on atomic factors. -/
private def mkStarFactor (starFn starInst f : Expr) : Expr :=
  let f := f.consumeMData
  if f.isAppOfArity ``Star.star 3 then
    (f.getArg! 2).consumeMData
  else
    mkApp3 starFn (f.consumeMData) starInst f -- unreachable fallback; we use raw `Star.star` below

private def applyStarToFactor (origStar : Expr) (f : Expr) : Expr :=
  let f := f.consumeMData
  if f.isAppOfArity ``Star.star 3 then
    (f.getArg! 2).consumeMData
  else
    -- `origStar` is `Star.star α inst _`; reuse its `α` and `inst`
    mkApp3 origStar.getAppFn (origStar.getArg! 0) (origStar.getArg! 1) f

/-- Distributes `*`, `•`, `star`, `+`, `-`, unary `-`, and unfolds project `def`s (up to `fuel`
steps) into signed normalized monomials `(isPos, factors)`. Returns `none` if expansion exceeds
128 monomials. -/
private partial def expandSignedMonomials (env : Environment) (fuel : Nat) (e : Expr) :
    MetaM (Option (List (Bool × List Expr))) := do
  let e := e.consumeMData
  if isZeroAtom e then
    return some []
  if isOneAtom e then
    return some [(true, [])]
  -- Unfold project `def`s (not Mathlib defs) so helper splits cannot hide multiplicities.
  if fuel > 0 then
    if let some c := e.getAppFn.constName? then
      if isProjectConst env c then
        if let some (.defnInfo _) := env.find? c then
          if let some unfolded ← unfoldDefinition? e then
            return ← expandSignedMonomials env (fuel - 1) unfolded
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Add.add 4 then
    let (a, b) := if e.isAppOfArity ``HAdd.hAdd 6 then (e.getArg! 4, e.getArg! 5)
                  else (e.getArg! 2, e.getArg! 3)
    let some ma ← expandSignedMonomials env fuel a | return none
    let some mb ← expandSignedMonomials env fuel b | return none
    let res := ma ++ mb
    return if res.length <= 128 then some res else none
  else if e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Sub.sub 4 then
    let (a, b) := if e.isAppOfArity ``HSub.hSub 6 then (e.getArg! 4, e.getArg! 5)
                  else (e.getArg! 2, e.getArg! 3)
    let some ma ← expandSignedMonomials env fuel a | return none
    let some mb ← expandSignedMonomials env fuel b | return none
    let res := ma ++ mb.map fun (s, fs) => (!s, fs)
    return if res.length <= 128 then some res else none
  else if e.isAppOfArity ``Neg.neg 3 then
    let some ma ← expandSignedMonomials env fuel (e.getArg! 2) | return none
    return some (ma.map fun (s, fs) => (!s, fs))
  else if e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Mul.mul 4 then
    let (a, b) := if e.isAppOfArity ``HMul.hMul 6 then (e.getArg! 4, e.getArg! 5)
                  else (e.getArg! 2, e.getArg! 3)
    let some ma ← expandSignedMonomials env fuel a | return none
    let some mb ← expandSignedMonomials env fuel b | return none
    if ma.length * mb.length > 128 then return none
    let mut out : List (Bool × List Expr) := []
    for (sa, fa) in ma do
      for (sb, fb) in mb do
        out := out ++ [(sa == sb, fa ++ fb)]
    return some out
  else if e.isAppOfArity ``HSMul.hSMul 6 || e.isAppOfArity ``SMul.smul 4 then
    let (c, a) := if e.isAppOfArity ``HSMul.hSMul 6 then (e.getArg! 4, e.getArg! 5)
                  else (e.getArg! 2, e.getArg! 3)
    let some mc ← expandSignedMonomials env fuel c | return none
    let some ma ← expandSignedMonomials env fuel a | return none
    if mc.length * ma.length > 128 then return none
    let mut out : List (Bool × List Expr) := []
    for (sc, fc) in mc do
      for (sa, fa) in ma do
        out := out ++ [(sc == sa, fc ++ fa)]
    return some out
  else if e.isAppOfArity ``Star.star 3 then
    let inner := (e.getArg! 2).consumeMData
    if inner.isAppOfArity ``Star.star 3 then
      return ← expandSignedMonomials env fuel (inner.getArg! 2)
    let some ma ← expandSignedMonomials env fuel inner | return none
    return some (ma.map fun (s, fs) => (s, fs.reverse.map (applyStarToFactor e)))
  else
    return some [(true, [e])]

/-- Computes net integer multiplicity of each monomial and returns those with
`|multiplicity| ≥ 2`. -/
private def findMultiplicityViolations (terms : List (Bool × List Expr)) :
    List (Int × List Expr) :=
  let rec tally (acc : List (Int × List Expr)) : List (Bool × List Expr) → List (Int × List Expr)
    | [] => acc
    | (s, fs) :: rest =>
      let delta : Int := if s then 1 else -1
      let rec update : List (Int × List Expr) → Option (List (Int × List Expr))
        | [] => none
        | (k, fs') :: tl =>
          if fs == fs' then some ((k + delta, fs') :: tl)
          else (update tl).map ((k, fs') :: ·)
      match update acc with
      | some acc' => tally acc' rest
      | none => tally ((delta, fs) :: acc) rest
  (tally [] terms).filter fun (k, _) => k.natAbs >= 2

private def ppMonomial (fs : List Expr) : MetaM String := do
  if fs.isEmpty then return "1"
  let parts ← fs.mapM fun f => do pure s!"{← ppExpr f}"
  return String.intercalate " * " parts

private partial def findDisallowedNumericConsts (env : Environment) (e : Expr) :
    MetaM (Array String) := do
  match evalPureNum? e with
  | some (true, _) => return #[]
  | some (false, desc) => return #[desc]
  | none =>
    let e := e.consumeMData
    let mut errs : Array String := #[]
    if isAlgOpRoot e then
      if let some terms ← expandSignedMonomials env 4 e then
        for (k, fs) in findMultiplicityViolations terms do
          errs := errs.push s!"mult {k} ({← ppMonomial fs})"
        -- Also recurse into atomic factors so nested expressions like `ω (x + x)` are caught.
        let mut seenFactors : List Expr := []
        for (_, fs) in terms do
          for f in fs do
            if !seenFactors.any (· == f) then
              seenFactors := f :: seenFactors
              errs := errs ++ (← findDisallowedNumericConsts env f)
        return errs
    match e with
    | .proj _ _ s =>
      let sub ← findDisallowedNumericConsts env s
      pure (errs ++ sub)
    | .lam n ty body _ =>
      let e1 ← findDisallowedNumericConsts env ty
      let e2 ← withLocalDeclD n ty fun fv => findDisallowedNumericConsts env (body.instantiate1 fv)
      pure (errs ++ e1 ++ e2)
    | .forallE n ty body _ =>
      let e1 ← findDisallowedNumericConsts env ty
      let e2 ← withLocalDeclD n ty fun fv => findDisallowedNumericConsts env (body.instantiate1 fv)
      pure (errs ++ e1 ++ e2)
    | .app fn arg =>
      let mut sub ← findDisallowedNumericConsts env fn
      let argTy ← inferType arg
      if !(← isProp argTy) && (← isClass? argTy).isNone then
        sub := sub ++ (← findDisallowedNumericConsts env arg)
      pure (errs ++ sub)
    | .letE n t v b _ =>
      let e0 ← findDisallowedNumericConsts env t
      let e1 ← findDisallowedNumericConsts env v
      let e2 ← withLetDecl n t v fun fv => findDisallowedNumericConsts env (b.instantiate1 fv)
      pure (errs ++ e0 ++ e1 ++ e2)
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ | .mdata _ _ => pure errs

private partial def findExternalLambdas (sIds : Array FVarId) (e : Expr) :
    MetaM (Array String) := do
  match e with
  | .mdata _ inner => findExternalLambdas sIds inner
  | .proj _ _ s => findExternalLambdas sIds s
  | .lam n ty body _ =>
    let mut errs : Array String := #[]
    if !(← isProp ty) && (← isClass? ty).isNone &&
        !ty.isSort && !ty.isAppOf `BoundedSystem && !isIntrinsicObsType ty sIds then
      errs := errs.push s!"external lambda binder ({n} : {← ppExpr ty})"
    let tyErrs ← findExternalLambdas sIds ty
    let tail ← withLocalDeclD n ty fun fv =>
      findExternalLambdas sIds (body.instantiate1 fv)
    pure (errs ++ tyErrs ++ tail)
  | .forallE n ty body _ =>
    let mut errs : Array String := #[]
    if !(← isProp ty) && (← isClass? ty).isNone &&
        !ty.isSort && !ty.isAppOf `BoundedSystem && !isIntrinsicObsType ty sIds then
      errs := errs.push s!"external ∀ binder ({n} : {← ppExpr ty})"
    let tyErrs ← findExternalLambdas sIds ty
    let tail ← withLocalDeclD n ty fun fv =>
      findExternalLambdas sIds (body.instantiate1 fv)
    pure (errs ++ tyErrs ++ tail)
  | .app fn arg =>
    let mut errs ← findExternalLambdas sIds fn
    let argTy ← inferType arg
    if !(← isProp argTy) && (← isClass? argTy).isNone then
      errs := errs ++ (← findExternalLambdas sIds arg)
    pure errs
  | .letE n t v b _ =>
    let e0 ← findExternalLambdas sIds t
    let e1 ← findExternalLambdas sIds v
    let e2 ← withLetDecl n t v fun fv => findExternalLambdas sIds (b.instantiate1 fv)
    pure (e0 ++ e1 ++ e2)
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => pure #[]

private partial def auditNestedBody (env : Environment) (modName declName : Name)
    (okClasses okConsts conclClasses conclConsts : NameSet)
    (systemIds otherIds : Array FVarId) (e : Expr) : MetaM (Array String) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Iff 2 || e.isAppOfArity ``Or 2 then
    let b1 ← auditNestedBody env modName declName okClasses okConsts conclClasses conclConsts
      systemIds otherIds (e.getArg! 0)
    let b2 ← auditNestedBody env modName declName okClasses okConsts conclClasses conclConsts
      systemIds otherIds (e.getArg! 1)
    pure (b1 ++ b2)
  else if e.isAppOfArity ``Not 1 then
    auditNestedBody env modName declName okClasses okConsts conclClasses conclConsts
      systemIds otherIds (e.getArg! 0)
  else if e.isAppOfArity ``Exists 2 || e.isAppOfArity ``ExistsUnique 2 then
    lambdaTelescope (e.getArg! 1) fun fvars body => do
      let mut errs : Array String := #[]
      let mut oIds := otherIds
      for fv in fvars do
        let decl ← fv.fvarId!.getDecl
        let ty ← inferType fv
        if !(← isProp ty) && (← isClass? ty).isNone && !ty.isSort &&
            !ty.isAppOf `BoundedSystem && !isIntrinsicObsType ty systemIds &&
            !allowedExternalTypeTheorems.contains declName then
          errs := errs.push
            s!"({modName}) {declName} [{decl.userName}]: external ∃ binder {← ppExpr ty}"
        if !allowedExternalTypeTheorems.contains declName then
          let badTy ← inspectConsts env conclClasses conclConsts ty
          unless badTy.isEmpty do
            errs := errs.push
              s!"({modName}) {declName} [{decl.userName}]: disallowed ∃ binder const(s) {badTy}"
          let badNums ← findDisallowedNumericConsts env ty
          unless badNums.isEmpty do
            let nums := badNums.toList.eraseDups
            errs := errs.push
              s!"({modName}) {declName} [{decl.userName}]: disallowed ∃ binder num(s) {nums}"
        oIds := oIds.push fv.fvarId!
      let tail ← auditNestedBody env modName declName okClasses okConsts conclClasses conclConsts
        systemIds oIds body
      pure (errs ++ tail)
  else if let .letE n t v b _ := e then
    let mut lErrs : Array String := #[]
    if !allowedExternalTypeTheorems.contains declName then
      let badT ← inspectConsts env conclClasses conclConsts t
      unless badT.isEmpty do
        lErrs := lErrs.push s!"({modName}) {declName} [{n}]: disallowed let type const(s) {badT}"
      let badV ← inspectConsts env conclClasses conclConsts v
      unless badV.isEmpty do
        lErrs := lErrs.push s!"({modName}) {declName} [{n}]: disallowed let value const(s) {badV}"
      let badNums := (← findDisallowedNumericConsts env t) ++ (← findDisallowedNumericConsts env v)
      unless badNums.isEmpty do
        lErrs := lErrs.push
          s!"({modName}) {declName} [{n}]: disallowed let num(s) {badNums.toList.eraseDups}"
    let vErrs ← findExternalLambdas systemIds v
    let vErrs := vErrs.map fun msg => s!"({modName}) {declName}: {msg}"
    let tIsObs := !(← isProp t) && isIntrinsicObsType t systemIds
    withLetDecl n t v fun fv => do
      let nextOIds := if tIsObs then otherIds.push fv.fvarId! else otherIds
      let tail ← auditNestedBody env modName declName okClasses okConsts conclClasses conclConsts
        systemIds nextOIds (b.instantiate1 fv)
      pure (lErrs ++ vErrs ++ tail)
  else if e.isForall then
    forallTelescope e fun fvars body => do
      let mut hypCount := fvars.size
      let mut negTarget? : Option Expr := none
      if body.isConstOf ``False && fvars.size > 0 then
        let lastTy ← inferType fvars[fvars.size - 1]!
        if ← isProp lastTy then
          hypCount := fvars.size - 1
          negTarget? := some lastTy
      let mut oIds := otherIds
      for i in [:hypCount] do
        let fv := fvars[i]!
        let ty ← inferType fv
        if !(← isProp ty) then oIds := oIds.push fv.fvarId!
      let mut errs : Array String := #[]
      for i in [:hypCount] do
        let fv := fvars[i]!
        let decl ← fv.fvarId!.getDecl
        let ty ← inferType fv
        if !(← isProp ty) && (← isClass? ty).isNone && !ty.isSort &&
            !ty.isAppOf `BoundedSystem && !isIntrinsicObsType ty systemIds &&
            !allowedExternalTypeTheorems.contains declName then
          errs := errs.push
            s!"({modName}) {declName} [{decl.userName}]: external nested ∀ binder {← ppExpr ty}"
        let bad ← inspectConsts env okClasses okConsts ty
        if !bad.isEmpty then
          errs := errs.push s!"({modName}) {declName} [{decl.userName}]: disallowed {bad}"
        let badNums ← findDisallowedNumericConsts env ty
        unless badNums.isEmpty do
          let nums := badNums.toList.eraseDups
          errs := errs.push
            s!"({modName}) {declName} [{decl.userName}]: disallowed numeric const(s) {nums}"
        if (← isProp ty) && !systemIds.isEmpty then
          for c in ← splitHypAtoms ty do
            if dependsOnAny c systemIds && !dependsOnAny c oIds && bad.isEmpty then
              let rendered ← ppExpr c
              errs := errs.push
                s!"({modName}) {declName} [{decl.userName}]: system-only hyp {rendered}"
      let negErrs ← match negTarget? with
        | some nt =>
          auditNestedBody env modName declName okClasses okConsts conclClasses conclConsts
            systemIds oIds nt
        | none => pure #[]
      let tail ← auditNestedBody env modName declName okClasses okConsts conclClasses conclConsts
        systemIds oIds body
      pure (errs ++ negErrs ++ tail)
  else
    let mut errs : Array String := #[]
    if !allowedExternalTypeTheorems.contains declName then
      let bad ← inspectConsts env conclClasses conclConsts e
      unless bad.isEmpty do
        errs := errs.push s!"({modName}) {declName}: disallowed conclusion const(s) {bad}"
      let badNums ← findDisallowedNumericConsts env e
      unless badNums.isEmpty do
        errs := errs.push
          s!"({modName}) {declName}: disallowed conclusion num(s) {badNums.toList.eraseDups}"
    else
      for c in e.getUsedConstants do
        if isProjectConst env c && (moduleOf env c).any witnessModules.contains then
          errs := errs.push s!"({modName}) {declName}: witness constant {c} in conclusion"
    for msg in ← findExternalLambdas systemIds e do
      errs := errs.push s!"({modName}) {declName}: {msg}"
    pure errs

private def auditPropType (env : Environment) (modName declName : Name)
    (conclClasses conclConsts : NameSet) (propTy : Expr) :
    MetaM (Nat × Bool × Array String) :=
  forallTelescope propTy fun fvars body => do
    let mut hypCount := fvars.size
    let mut negTarget? : Option Expr := none
    if body.isConstOf ``False && fvars.size > 0 then
      let lastTy ← inferType fvars[fvars.size - 1]!
      if ← isProp lastTy then
        hypCount := fvars.size - 1
        negTarget? := some lastTy
    let mut sIds : Array FVarId := #[]
    let mut oIds : Array FVarId := #[]
    let mut firstOk := false
    let mut eAcc : Array String := #[]
    for i in [:hypCount] do
      let fv := fvars[i]!
      let ty ← inferType fv
      if ty.isAppOf `BoundedSystem then
        sIds := sIds.push fv.fvarId!
        if i == 0 then firstOk := true
      else if !(← isProp ty) then
        oIds := oIds.push fv.fvarId!
    for i in [:hypCount] do
      let fv := fvars[i]!
      let decl ← fv.fvarId!.getDecl
      let ty ← inferType fv
      if ty.isSort && !allowedExternalTypeTheorems.contains declName then
        eAcc := eAcc.push
          s!"({modName}) {declName} [{decl.userName}]: external Type binder {ty}"
      else if !ty.isSort && !(← isProp ty) && !ty.isAppOf `BoundedSystem &&
          !isIntrinsicObsType ty sIds && !allowedExternalTypeTheorems.contains declName then
        let rendered ← ppExpr ty
        eAcc := eAcc.push
          s!"({modName}) {declName} [{decl.userName}]: external data binder {rendered}"
      let bad ← inspectConsts env allowedHypClasses allowedHypConstants ty
      if !bad.isEmpty then
        eAcc := eAcc.push s!"({modName}) {declName} [{decl.userName}]: disallowed {bad}"
      let badNums ← findDisallowedNumericConsts env ty
      unless badNums.isEmpty do
        let nums := badNums.toList.eraseDups
        eAcc := eAcc.push
          s!"({modName}) {declName} [{decl.userName}]: disallowed numeric const(s) {nums}"
      if (← isProp ty) && !sIds.isEmpty then
        for c in ← splitHypAtoms ty do
          if dependsOnAny c sIds && !dependsOnAny c oIds && bad.isEmpty then
            let rendered ← ppExpr c
            eAcc := eAcc.push
              s!"({modName}) {declName} [{decl.userName}]: system-only hyp {rendered}"
    let negErrs ← match negTarget? with
      | some nt =>
        auditNestedBody env modName declName allowedHypClasses allowedHypConstants
          conclClasses conclConsts sIds oIds nt
      | none => pure #[]
    let nestErrs ← auditNestedBody env modName declName allowedHypClasses allowedHypConstants
      conclClasses conclConsts sIds oIds body
    pure (sIds.size, firstOk, eAcc ++ negErrs ++ nestErrs)

def auditProject : MetaM Unit := do
  let env ← getEnv
  let mut errs : Array String := #[]

  -- Check every `.lean` source file in the repo is imported and audited.
  for m in ← sourceModules "." .anonymous do
    if m == `AuditProject || m == `lakefile then continue
    if libraryRoots.contains m.getRoot then
      errs := errs.push s!"local file posing as a library module: {m}"
    else if !env.header.moduleNames.contains m then
      errs := errs.push s!"source file never imported, so never audited: {m}"

  -- No non-witness declaring module may directly or transitively import a witness module.
  let mods := env.header.moduleNames
  let mut reachesWitness : NameSet := witnessModules
  let mut changed := true
  while changed do
    changed := false
    for i in [:mods.size] do
      let m := mods[i]!
      if !reachesWitness.contains m then
        if env.header.moduleData[i]!.imports.any (reachesWitness.contains ·.module) then
          reachesWitness := reachesWitness.insert m
          changed := true
  let declares (m : Name) : Bool :=
    env.constants.map₁.toList.any fun (c, _) => moduleOf env c == some m
  for i in [:mods.size] do
    let m := mods[i]!
    if isProjectModule m && !witnessModules.contains m then
      if reachesWitness.contains m && declares m then
        errs := errs.push s!"{m} declares things and (transitively) imports a witness module"

  let defClasses := allowedHypClasses.union allowedDefClassesExtra
  let conclClasses := defClasses.union allowedConclClassesExtra
  let conclConsts :=
    (allowedDefConstants.union allowedHypConstants).union allowedConclConstantsExtra
  let mut checked := 0

  for (declName, info) in env.constants.map₁.toList do
    unless isProjectConst env declName do continue
    let modName := (moduleOf env declName).getD .anonymous
    checked := checked + 1

    -- Axiom check applies to EVERY project constant.
    let badAx := (← collectAxioms declName).filter (!standardAxioms.contains ·)
    unless badAx.isEmpty do
      errs := errs.push s!"({modName}) {declName}: forbidden axiom(s) {badAx.toList}"

    if info matches .axiomInfo _ | .opaqueInfo _ then
      errs := errs.push s!"({modName}) {declName}: axiom / opaque declaration"
      continue

    if witnessModules.contains modName then continue
    if cuntzEngineModules.contains modName then
      if (privateToUserName? declName).isNone then
        match info with
        | .thmInfo _ => pure ()
        | _ =>
          errs := errs.push
            s!"({modName}) {declName}: non-theorem public declaration in cuntzEngineModules"
      continue
    if (← isSystemMember env declName) || (← isCompilerAux env declName) then continue

    match info with
    | .inductInfo _ =>
      errs := errs.push s!"({modName}) {declName}: extra inductive / structure / class"
    | .defnInfo d =>
      let (isDataDef, isPredDef, isTypeDef) ← forallTelescope d.type fun _ body => do
        pure (!(← isProp body) && !body.isSort, body == .sort .zero,
          body.isSort && body != .sort .zero)
      if !isDataDef && !isPredDef && !isTypeDef then
        let (sysCount, firstIsSys, localErrs) ←
          auditPropType env modName declName conclClasses conclConsts d.type
        if sysCount != 1 || !firstIsSys then
          let msg := s!"proof def must take 1 `BoundedSystem` first (found {sysCount})"
          errs := errs.push s!"({modName}) {declName}: {msg}"
        errs := errs ++ localErrs
      else
        let (sysCount, firstIsSys, hasDepDataArg, defHypErrs) ←
          forallTelescope d.type fun fvars _ => do
            let mut sIds : Array FVarId := #[]
            let mut oIds : Array FVarId := #[]
            let mut firstOk := false
            let mut allValid := true
            let mut hasObs := false
            let mut hErrs : Array String := #[]
            for i in [:fvars.size] do
              let fv := fvars[i]!
              let ty ← inferType fv
              if ty.isAppOf `BoundedSystem then
                sIds := sIds.push fv.fvarId!
                if i == 0 then firstOk := true
              else if ← isProp ty then
                if !dependsOnAny ty sIds then allValid := false
              else if isIntrinsicObsType ty sIds then
                hasObs := true
                oIds := oIds.push fv.fvarId!
              else
                allValid := false
            for fv in fvars do
              let ty ← inferType fv
              if ← isProp ty then
                let decl ← fv.fvarId!.getDecl
                let badH ← inspectConsts env allowedHypClasses allowedHypConstants ty
                unless badH.isEmpty do
                  hErrs := hErrs.push
                    s!"({modName}) {declName} [{decl.userName}]: disallowed def hyp {badH}"
                let badNums ← findDisallowedNumericConsts env ty
                unless badNums.isEmpty do
                  let nums := badNums.toList.eraseDups
                  let msg := s!"disallowed def hyp num(s) {nums}"
                  hErrs := hErrs.push s!"({modName}) {declName} [{decl.userName}]: {msg}"
                if !sIds.isEmpty then
                  for c in ← splitHypAtoms ty do
                    if dependsOnAny c sIds && !dependsOnAny c oIds && badH.isEmpty then
                      let rendered ← ppExpr c
                      hErrs := hErrs.push
                        s!"({modName}) {declName} [{decl.userName}]: system-only def hyp {rendered}"
                let nestH ← auditNestedBody env modName declName allowedHypClasses
                  allowedHypConstants conclClasses conclConsts sIds oIds ty
                hErrs := hErrs ++ nestH
            pure (sIds.size, firstOk, allValid && hasObs, hErrs)
        if sysCount != 1 || !firstIsSys then
          errs := errs.push
            s!"({modName}) {declName}: def must take 1 `BoundedSystem` first (found {sysCount})"
        if sysCount > 0 && !hasDepDataArg then
          errs := errs.push
            s!"({modName}) {declName}: system-only data def without internal observable args"
        errs := errs ++ defHypErrs
        if isPredDef then
          let bad ← inspectConsts env allowedHypClasses allowedHypConstants d.value
          unless bad.isEmpty do
            errs := errs.push s!"({modName}) {declName}: disallowed predicate const(s) {bad}"
        if isDataDef || isTypeDef then
          let badV ← inspectConsts env defClasses allowedDefConstants d.value
          let badR ← forallTelescope d.type fun _ ret =>
            inspectConsts env defClasses allowedDefConstants ret
          let badAll := (badV ++ badR).eraseDups
          unless badAll.isEmpty do
            errs := errs.push s!"({modName}) {declName}: disallowed def const(s) {badAll}"
        let badDefNums ← findDisallowedNumericConsts env d.value
        unless badDefNums.isEmpty do
          errs := errs.push
            s!"({modName}) {declName}: disallowed def num(s) {badDefNums.toList.eraseDups}"
        -- Audit internal lambdas inside the definition body using `d.value`'s own `BoundedSystem`
        -- FVar.
        let defLamErrs ← lambdaTelescope d.value fun fvars body => do
          let mut sIds : Array FVarId := #[]
          for fv in fvars do
            if (← inferType fv).isAppOf `BoundedSystem then
              sIds := sIds.push fv.fvarId!
          if sIds.isEmpty then pure #[]
          else findExternalLambdas sIds body
        for msg in defLamErrs do
          errs := errs.push s!"({modName}) {declName}: {msg}"
    | .thmInfo t =>
      let (sysCount, firstIsSys, localErrs) ←
        auditPropType env modName declName conclClasses conclConsts t.type
      if sysCount != 1 || !firstIsSys then
        errs := errs.push
          s!"({modName}) {declName}: thm must take 1 `BoundedSystem` first (found {sysCount})"
      errs := errs ++ localErrs
    | _ => pure ()

  unless errs.isEmpty do
    let body := String.intercalate "\n" (errs.qsort (· < ·)).toList
    throwError m!"audit FAILED ({errs.size} finding(s)):\n{body}"

  logInfo m!"audit passed: {checked} project constants, nothing flagged!"

#eval auditProject
