import BoundedSystem
import Lean

open Lean Meta

/-- Concrete model and counterexample modules allowed to reference `ℓ²` / `Matrix` witness
constructors. -/
def witnessModules : NameSet :=
  { `BoundedSystem.CuntzModel, `BoundedSystem.AxiomNecessity }

/-- Structural `O₂` C⋆-rigidity engine imported by `System.lean` before `BoundedSystem` is
defined. -/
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

/-- Typeclasses allowed in theorem hypotheses and predicate bodies over `B.Alg`. -/
def allowedHypClasses : NameSet :=
  { `Add, `AddCommGroup, `AddCommMonoid, `AddGroup, `AddGroupWithOne, `AddMonoidWithOne, `Algebra,
    `BoundedOrder, `CStarAlgebra, `CStarRing, `CommCStarAlgebra, `CommSemiring, `CompleteLattice,
    `DFunLike, `Distrib, `DivInvMonoid, `HAdd, `HDiv, `HMul, `HPow, `HSMul, `HSub, `Insert, `Inv,
    `InvolutiveStar, `IsClosed, `IsSemitopologicalRing, `LE, `LT, `Lattice, `Membership, `Module,
    `Monoid, `Mul, `MulZeroClass, `NatCast, `Neg, `NegZeroClass, `NonAssocRing, `NonAssocSemiring,
    `NonUnitalCStarAlgebra, `NonUnitalCommRing, `NonUnitalNonAssocCommRing,
    `NonUnitalNonAssocSemiring, `NonUnitalNormedRing, `NonUnitalRing, `NonUnitalSeminormedRing,
    `NonUnitalSemiring, `Nontrivial, `Norm, `NormedAlgebra, `NormedField, `NormedRing, `NormedSpace,
    `OfNat, `One, `OrderTop, `PartialOrder, `Pow, `Preorder, `PseudoMetricSpace, `Ring, `Semifield,
    `SemilatticeSup, `SeminormedAddCommGroup, `SeminormedCommRing, `SeminormedRing, `Semiring,
    `SetLike, `Singleton, `Star, `StarAddMonoid, `StarModule, `StarOrderedRing, `StarRing, `Sub,
    `SubNegMonoid, `SubNegZeroMonoid, `SubtractionCommMonoid, `Top, `UniformSpace, `Zero }

/-- Constants allowed in theorem hypotheses and predicate bodies. -/
def allowedHypConstants : NameSet :=
  { `And, `Bool, `BoundedSystem, `BoundedSystem.Alg, `BoundedSystem.Dir, `Commute, `Complex,
    `Complex.I, `Complex.ofReal, `Complex.re, `ContinuousLinearMap, `ContinuousLinearMap.funLike,
    `Eq, `Finset.range, `Finset.sum, `Iff, `IsSelfAdjoint, `LinearMap, `LinearMap.instFunLike,
    `List, `Nat, `Nat.cast, `Ne, `Not, `PositiveLinearMap, `PositiveLinearMap.GNS,
    `PositiveLinearMap.PreGNS, `PositiveLinearMap.instFunLike, `Real, `Real.exp, `RingHom.id, `Set,
    `StarAlgEquiv, `StarAlgEquiv.instFunLike, `StarAlgEquiv.toStarAlgHom, `StarAlgHom,
    `StarAlgHom.instFunLike, `StarAlgebra.adjoin, `StarSubalgebra,
    `StarSubalgebra.topologicalClosure, `StrongDual, `Submodule }

/-- Typeclasses forced inside framework data definition bodies/return types. -/
def allowedDefClassesExtra : NameSet :=
  { `AddCommMagma, `AddCommSemigroup, `AddZero, `AddZeroClass, `CommCStarAlgebra,
    `CompleteLinearOrder, `ConditionallyCompleteLinearOrder, `ConditionallyCompleteLinearOrderBot,
    `ConditionallyCompletePartialOrder, `ConditionallyCompletePartialOrderSup, `Decidable,
    `DenselyNormedField, `DistribSMul, `DivisionRing, `EquivLike, `Field, `InnerProductSpace,
    `IsStarNormal, `IsTopologicalDivisionRing, `IsTopologicalRing, `MetricSpace, `MulOne,
    `MulOneClass, `MulZeroOneClass, `NonAssocSemiring, `NonUnitalCommCStarAlgebra,
    `NonUnitalIsometricContinuousFunctionalCalculus, `NonUnitalNonAssocRing,
    `NonUnitalSeminormedCommRing, `NontriviallyNormedField, `NormedAddCommGroup,
    `NormedDivisionRing, `RCLike, `SMul, `SMulZeroClass, `SeminormedCommRing, `Sub,
    `TopologicalSpace }

/-- Constants forced inside framework data definition bodies/return types. -/
def allowedDefConstants : NameSet :=
  { `AddHom.mk, `AlgHom.toLinearMap, `And, `Bool, `BoundedSystem, `BoundedSystem.Alg,
    `BoundedSystem.Dir, `Complex, `Complex.I, `Complex.ofReal, `Complex.re, `ContinuousLinearMap,
    `ContinuousLinearMap.comp, `ContinuousLinearMap.completion, `ContinuousLinearMap.flip,
    `ContinuousLinearMap.funLike, `ContinuousLinearMap.mul, `ContinuousLinearMap.toLinearMap,
    `ENNReal, `ENNReal.ofReal, `Eq, `Equiv.mk, `EquivLike.toFunLike, `Exists, `Finset.filter,
    `Finset.range, `Finset.sum, `IsSelfAdjoint, `LinearEquiv, `LinearEquiv.mk,
    `LinearEquiv.toLinearMap, `LinearIsometry, `LinearIsometry.mk,
    `LinearIsometry.toContinuousLinearMap, `LinearIsometryEquiv, `LinearIsometryEquiv.mk,
    `LinearMap, `LinearMap.comp, `LinearMap.instFunLike, `LinearMap.mk, `LinearMap.mkContinuous,
    `List, `List.brecOn, `Nat, `Nat.brecOn, `Nat.cast, `NormedSpace.exp, `PositiveLinearMap,
    `PositiveLinearMap.GNS, `PositiveLinearMap.PreGNS, `PositiveLinearMap.gnsStarAlgHom,
    `PositiveLinearMap.instFunLike, `PositiveLinearMap.mk, `PositiveLinearMap.ofPreGNS,
    `PositiveLinearMap.toLinearMap, `PositiveLinearMap.toPreGNS, `Real, `Real.log, `RingEquiv.mk,
    `RingHom.id, `Set, `Set.centralizer, `Set.ofPred, `StarAlgEquiv, `StarAlgEquiv.instFunLike,
    `StarAlgEquiv.mk, `StarAlgEquiv.symm, `StarAlgEquiv.toStarAlgHom, `StarAlgHom,
    `StarAlgHom.instFunLike, `StarAlgHom.toAlgHom, `StarRingEquiv.mk, `StarSubalgebra,
    `StarSubalgebra.mk, `StrongDual, `Subalgebra.mk, `Submonoid.mk, `Subsemigroup.mk,
    `Subsemiring.mk, `UniformSpace.Completion, `UniformSpace.Completion.coe', `iSup, `ite }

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
      continue
    let (kind, cls?) ← classifyConst env c
    match kind, cls? with
    | "proof", _ => pure ()
    | "class", some cl | "classProj", some cl | "instance", some cl =>
      if !okClasses.contains cl then bad := bad.push cl
    | _, _ =>
      if !okConsts.contains c then bad := bad.push c
  pure bad.toList.eraseDups

private partial def splitConjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then
    splitConjuncts (e.getArg! 0) ++ splitConjuncts (e.getArg! 1)
  else
    [e]

private partial def auditNestedBody (env : Environment) (modName declName : Name)
    (okClasses okConsts : NameSet) (systemIds otherIds : Array FVarId) (e : Expr) :
    MetaM (Array String) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Iff 2 || e.isAppOfArity ``Or 2 then
    let b1 ← auditNestedBody env modName declName okClasses okConsts systemIds otherIds
      (e.getArg! 0)
    let b2 ← auditNestedBody env modName declName okClasses okConsts systemIds otherIds
      (e.getArg! 1)
    pure (b1 ++ b2)
  else if e.isAppOfArity ``Not 1 then
    auditNestedBody env modName declName okClasses okConsts systemIds otherIds (e.getArg! 0)
  else if e.isAppOfArity ``Exists 2 || e.isAppOfArity ``ExistsUnique 2 then
    lambdaTelescope (e.getArg! 1) fun fvars body => do
      let mut oIds := otherIds
      for fv in fvars do
        oIds := oIds.push fv.fvarId!
      auditNestedBody env modName declName okClasses okConsts systemIds oIds body
  else if let .letE n t v b _ := e then
    withLetDecl n t v fun fv =>
      auditNestedBody env modName declName okClasses okConsts systemIds
        (otherIds.push fv.fvarId!) (b.instantiate1 fv)
  else if e.isForall then
    forallTelescope e fun fvars body => do
      let mut hypCount := fvars.size
      if body.isConstOf ``False && fvars.size > 0 then
        let lastTy ← inferType fvars[fvars.size - 1]!
        if ← isProp lastTy then hypCount := fvars.size - 1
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
        let bad ← inspectConsts env okClasses okConsts ty
        if !bad.isEmpty then
          errs := errs.push s!"  ({modName}) {declName} [{decl.userName}]: disallowed {bad}"
        if (← isProp ty) && !systemIds.isEmpty then
          for c in splitConjuncts ty do
            if dependsOnAny c systemIds && !dependsOnAny c oIds && bad.isEmpty then
              let rendered ← ppExpr c
              errs := errs.push
                s!"  ({modName}) {declName} [{decl.userName}]: system-only hyp {rendered}"
      let tail ← auditNestedBody env modName declName okClasses okConsts systemIds oIds body
      pure (errs ++ tail)
  else
    pure #[]

def auditHypotheses : MetaM Unit := do
  let env ← getEnv
  let mut errs : Array String := #[]

  -- Check every `.lean` source file in the repo is imported and audited.
  for m in ← sourceModules "." .anonymous do
    if m == `AuditProject || m == `lakefile then continue
    if libraryRoots.contains m.getRoot then
      errs := errs.push s!"local file posing as a library module: {m}"
    else if !env.header.moduleNames.contains m then
      errs := errs.push s!"source file never imported, so never audited: {m}"

  -- No non-witness declaring module may import a witness module.
  let mods := env.header.moduleNames
  let declares (m : Name) : Bool :=
    env.constants.map₁.toList.any fun (c, _) => moduleOf env c == some m
  for i in [:mods.size] do
    let m := mods[i]!
    if isProjectModule m && !witnessModules.contains m then
      if env.header.moduleData[i]!.imports.any (witnessModules.contains ·.module) && declares m then
        errs := errs.push s!"{m} declares things and imports a witness module"

  let defClasses := allowedHypClasses.union allowedDefClassesExtra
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

    if (witnessModules.contains modName) || (cuntzEngineModules.contains modName) then continue
    if (← isSystemMember env declName) || (← isCompilerAux env declName) then continue

    match info with
    | .inductInfo _ =>
      errs := errs.push s!"({modName}) {declName}: extra inductive / structure / class"
    | .defnInfo d =>
      -- Check if first binder is `BoundedSystem`.
      let (sysCount, firstIsSys, hasDepDataArg) ← forallTelescope d.type fun fvars _ => do
        let mut sIds : Array FVarId := #[]
        let mut firstOk := false
        let mut depArg := false
        for i in [:fvars.size] do
          let fv := fvars[i]!
          let ty ← inferType fv
          if ty.isAppOf `BoundedSystem then
            sIds := sIds.push fv.fvarId!
            if i == 0 then firstOk := true
          else if !(← isProp ty) && dependsOnAny ty sIds then
            depArg := true
        pure (sIds.size, firstOk, depArg)
      if sysCount != 1 || !firstIsSys then
        errs := errs.push
          s!"({modName}) {declName}: def must take 1 `BoundedSystem` first (found {sysCount})"
      let (isDataDef, isPredDef, isTypeDef) ← forallTelescope d.type fun _ body => do
        pure (!(← isProp body) && !body.isSort, body == .sort .zero,
          body.isSort && body != .sort .zero)
      if (isDataDef || isTypeDef) && sysCount > 0 && !hasDepDataArg then
        errs := errs.push
          s!"({modName}) {declName}: system-only data def without internal observable args"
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
    | .thmInfo t =>
      let (sysCount, firstIsSys, localErrs) ← forallTelescope t.type fun fvars body => do
        let mut hypCount := fvars.size
        if body.isConstOf ``False && fvars.size > 0 then
          let lastTy ← inferType fvars[fvars.size - 1]!
          if ← isProp lastTy then hypCount := fvars.size - 1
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
              s!"  ({modName}) {declName} [{decl.userName}]: external Type binder {ty}"
          let bad ← inspectConsts env allowedHypClasses allowedHypConstants ty
          if !bad.isEmpty then
            eAcc := eAcc.push s!"  ({modName}) {declName} [{decl.userName}]: disallowed {bad}"
          if (← isProp ty) && !sIds.isEmpty then
            for c in splitConjuncts ty do
              if dependsOnAny c sIds && !dependsOnAny c oIds && bad.isEmpty then
                let rendered ← ppExpr c
                eAcc := eAcc.push
                  s!"  ({modName}) {declName} [{decl.userName}]: system-only hyp {rendered}"
        let nestErrs ← auditNestedBody env modName declName allowedHypClasses allowedHypConstants
          sIds oIds body
        pure (sIds.size, firstOk, eAcc ++ nestErrs)
      if sysCount != 1 || !firstIsSys then
        errs := errs.push
          s!"({modName}) {declName}: thm must take 1 `BoundedSystem` first (found {sysCount})"
      errs := errs ++ localErrs
    | _ => pure ()

  unless errs.isEmpty do
    let body := String.intercalate "\n" (errs.qsort (· < ·)).toList
    throwError m!"hypothesis audit FAILED ({errs.size} finding(s)):\n{body}"

  logInfo m!"audit passed: {checked} project constants, nothing flagged!"

#eval auditHypotheses
