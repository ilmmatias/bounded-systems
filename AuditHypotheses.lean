import BoundedSystem
import Lean

open Lean Meta

/-- Whitelist of system-dependent non-propositional data heads allowed in `B`-theorems. -/
def allowedDependentDataHeads : NameSet :=
  { `BoundedSystem.Alg }

/-- Whitelist of non-system-dependent data heads allowed in `B`-theorems. -/
def allowedExternalDataHeads : NameSet :=
  { ``Nat }

/-- Whitelist of impossibility theorems that quantify over arbitrary external `Type*`. -/
def allowedExternalTypeTheorems : NameSet :=
  { ``BoundedSystem.not_nonempty_starAlgEquiv_prod }

/-- Whitelist of theorems quantifying over a function on `B.Alg`. -/
def allowedDependentFuncTheorems : NameSet :=
  ∅

/-- Lean/Mathlib typeclasses forced in top-level hypotheses of `BoundedSystem` theorems. -/
def allowedSystemHypClasses : NameSet :=
  { `AddCommMonoid, `AddGroupWithOne, `AddMonoidWithOne, `CStarAlgebra, `CommSemiring, `Distrib,
    `HMul, `InvolutiveStar, `LE, `MulZeroClass, `NonAssocRing, `NonUnitalNonAssocSemiring,
    `Nontrivial, `NormedRing, `OfNat, `Ring, `Star, `StarAddMonoid, `StarRing }

/-- Non-class constants forced in top-level hypotheses of `BoundedSystem` theorems. -/
def allowedSystemHypConstants : NameSet :=
  { `BoundedSystem, `BoundedSystem.Alg, `Eq, `Nat, `Ne }

/-- Lean/Mathlib typeclasses forced in nested `∀`-binders inside `BoundedSystem` conclusions. -/
def allowedSystemNestedClasses : NameSet :=
  { `Add, `AddCommMonoid, `AddGroupWithOne, `AddMonoidWithOne, `Algebra, `CStarAlgebra,
    `CommSemiring, `DFunLike, `Distrib, `HAdd, `HMul, `HPow, `HSMul, `InvolutiveStar, `IsClosed,
    `LE, `LT, `Membership, `Module, `Monoid, `Mul, `MulZeroClass, `NatCast, `NonAssocRing,
    `NonUnitalCStarAlgebra, `NonUnitalNonAssocSemiring, `NonUnitalSeminormedRing, `Norm,
    `NormedAlgebra, `NormedField, `NormedRing, `NormedSpace, `OfNat, `One, `PartialOrder, `Pow,
    `PseudoMetricSpace, `Ring, `Semifield, `SeminormedAddCommGroup, `SeminormedRing, `Semiring,
    `SetLike, `Star, `StarAddMonoid, `StarRing, `UniformSpace, `Zero }

/-- Non-class constants forced in nested `∀`-binders inside `BoundedSystem` conclusions. -/
def allowedSystemNestedConstants : NameSet :=
  { `BoundedSystem.Alg, `Complex, `Eq, `Nat, `Ne, `PositiveLinearMap,
    `PositiveLinearMap.instFunLike, `Real, `StarAlgEquiv, `StarAlgEquiv.instFunLike,
    `StarSubalgebra }

/-- Lean/Mathlib typeclasses forced in `{A : Type*}` theorem/def hypotheses and predicates. -/
def allowedExternalHypClasses : NameSet :=
  { `Add, `AddCommGroup, `AddCommMonoid, `AddGroup, `AddGroupWithOne, `AddMonoidWithOne, `Algebra,
    `CStarAlgebra, `CStarRing, `CommSemiring, `DFunLike, `Distrib, `DivInvMonoid, `HAdd, `HDiv,
    `HMul, `HPow, `HSMul, `HSub, `Inv, `InvolutiveStar, `IsClosed, `LE, `LT, `Membership, `Module,
    `Monoid, `Mul, `MulZeroClass, `NatCast, `Neg, `NegZeroClass, `NonAssocRing,
    `NonUnitalCStarAlgebra, `NonUnitalCommRing, `NonUnitalNonAssocCommRing,
    `NonUnitalNonAssocSemiring, `NonUnitalNormedRing, `NonUnitalRing, `NonUnitalSeminormedRing,
    `NonUnitalSemiring, `Nontrivial, `Norm, `NormedAlgebra, `NormedField, `NormedRing, `NormedSpace,
    `OfNat, `One, `PartialOrder, `Pow, `Preorder, `PseudoMetricSpace, `Ring, `Semifield,
    `SeminormedAddCommGroup, `SeminormedRing, `Semiring, `SetLike, `Star, `StarAddMonoid,
    `StarModule, `StarOrderedRing, `StarRing, `SubNegMonoid, `SubNegZeroMonoid,
    `SubtractionCommMonoid, `UniformSpace, `Zero }

/-- Lean/Mathlib non-class constants forced in `{A : Type*}` theorem/def hypotheses and
predicates. -/
def allowedExternalHypConstants : NameSet :=
  { `And, `Commute, `Complex, `Complex.I, `Complex.ofReal, `Complex.re, `Eq, `Finset.range,
    `Finset.sum, `IsSelfAdjoint, `Nat, `Nat.cast, `Ne, `Not, `PositiveLinearMap,
    `PositiveLinearMap.GNS, `PositiveLinearMap.PreGNS, `PositiveLinearMap.instFunLike, `Real,
    `Real.exp, `Set, `StarAlgEquiv, `StarAlgEquiv.instFunLike, `StarAlgEquiv.toStarAlgHom,
    `StarAlgHom, `StarAlgHom.instFunLike, `StarSubalgebra }

/-- Lean/Mathlib typeclasses forced inside framework data definition bodies. -/
def allowedDefClassesExtra : NameSet :=
  { `AddCommMagma, `AddCommSemigroup, `AddZero, `AddZeroClass, `CommCStarAlgebra,
    `CompleteLinearOrder, `ConditionallyCompleteLinearOrder, `ConditionallyCompleteLinearOrderBot,
    `ConditionallyCompletePartialOrder, `ConditionallyCompletePartialOrderSup, `Decidable,
    `DistribSMul, `DivisionRing, `EquivLike, `Field, `InnerProductSpace, `IsStarNormal,
    `IsTopologicalDivisionRing, `IsTopologicalRing, `MetricSpace, `MulOne, `MulOneClass,
    `MulZeroOneClass, `NonAssocSemiring, `NonUnitalIsometricContinuousFunctionalCalculus,
    `NonUnitalSeminormedCommRing, `NormedAddCommGroup, `NormedDivisionRing, `RCLike, `SMul,
    `SMulZeroClass, `SeminormedCommRing, `Sub }

/-- Lean/Mathlib non-class constants forced inside framework data definition bodies. -/
def allowedDefExternalConstants : NameSet :=
  { `AddHom.mk, `AlgHom.toLinearMap, `And, `Complex, `Complex.I, `Complex.ofReal, `Complex.re,
    `ContinuousLinearMap, `ContinuousLinearMap.completion, `ContinuousLinearMap.funLike, `ENNReal,
    `ENNReal.ofReal, `Eq, `Equiv.mk, `EquivLike.toFunLike, `Exists, `Finset.filter, `Finset.range,
    `Finset.sum, `IsSelfAdjoint, `LinearEquiv, `LinearEquiv.mk, `LinearEquiv.toLinearMap,
    `LinearIsometry, `LinearIsometry.mk, `LinearIsometry.toContinuousLinearMap,
    `LinearIsometryEquiv, `LinearIsometryEquiv.mk, `LinearMap, `LinearMap.comp,
    `LinearMap.instFunLike, `LinearMap.mk, `LinearMap.mkContinuous, `Nat, `NormedSpace.exp,
    `PositiveLinearMap, `PositiveLinearMap.GNS, `PositiveLinearMap.PreGNS,
    `PositiveLinearMap.gnsStarAlgHom, `PositiveLinearMap.instFunLike, `PositiveLinearMap.mk,
    `PositiveLinearMap.ofPreGNS, `PositiveLinearMap.toLinearMap, `PositiveLinearMap.toPreGNS,
    `Real, `Real.log, `RingEquiv.mk, `RingHom.id, `Set, `Set.centralizer, `Set.ofPred,
    `StarAlgEquiv, `StarAlgEquiv.instFunLike, `StarAlgEquiv.mk, `StarAlgEquiv.symm,
    `StarAlgEquiv.toStarAlgHom, `StarAlgHom, `StarAlgHom.instFunLike, `StarAlgHom.toAlgHom,
    `StarRingEquiv.mk, `StarSubalgebra, `StarSubalgebra.mk, `StrongDual, `Subalgebra.mk,
    `Submonoid.mk, `Subsemigroup.mk, `Subsemiring.mk, `UniformSpace.Completion,
    `UniformSpace.Completion.coe', `iSup }

/-- Concrete model and counterexample modules allowed to reference `ℓ²` witness constructors. -/
def witnessModules : NameSet :=
  { `BoundedSystem.CuntzModel, `BoundedSystem.AxiomNecessity }

/-- Mathlib classes forced inside concrete witness / counterexample modules. -/
def allowedWitnessClassesExtra : NameSet :=
  { `AddCommMonoidWithOne, `AddMonoid, `AddSubmonoidClass, `AddZero, `AddZeroClass, `BEq,
    `CommRing, `DenselyNormedField, `DistribSMul, `DivisionRing, `HMod, `InfSet, `Inner, `Insert,
    `IsTopologicalAddGroup, `Mod, `NonUnitalCommCStarAlgebra, `NormedCommRing, `SMulZeroClass,
    `Singleton, `SubsemiringClass, `TopologicalSpace }

/-- Mathlib constants forced in concrete witness / counterexample hypotheses and defs. -/
def allowedWitnessConstantsExtra : NameSet :=
  { `AddSubgroup, `Bool, `Bool.false, `Bool.not, `Bool.true, `Bool.xor, `Function.Injective,
    `LinearIsometry, `List, `List.cons, `List.foldr, `List.getLast?, `List.length, `List.map,
    `List.nil, `Option, `Option.some, `OrthogonalFamily, `OrthogonalFamily.linearIsometry, `PreLp,
    `Prod, `Prod.fst, `Prod.mk, `Prod.snd, `StarAlgebra.adjoin, `StarSubalgebra.topologicalClosure,
    `Submodule, `Subtype, `Subtype.instDecidableEq, `Subtype.mk, `Subtype.val, `Unit, `dite, `id,
    `inferInstance, `instDecidableEqBool, `instDecidableEqList, `instDecidableEqNat,
    `instDecidableEqProd, `ite, `lp, `lp.single }

/-- Explicit per-theorem extras for impossibility / finite-dimensional contrast theorems. -/
def allowedSpecialExtra (declName : Name) : NameSet × NameSet :=
  if declName == `BoundedSystem.not_nonempty_starAlgEquiv_prod then
    ({ `Algebra }, { `Complex })
  else if declName == `BoundedSystem.not_exists_cuntz_splitting_of_finiteDimensional then
    ({ `Field }, { `FiniteDimensional })
  else if declName == `eq_of_unitary_transfer ||
      declName == `not_exists_unitary_transfer_of_ne then
    ({ `Fintype }, { `Fin, `Matrix, `Matrix.conjTranspose, `instDecidableEqFin })
  else
    ({}, {})

private def dependsOnAny (e : Expr) (ids : Array FVarId) : Bool :=
  ids.any fun id => e.containsFVar id

private def typeHeadName? (e : Expr) : Option Name :=
  e.getAppFn.constName?

private def isLocalTo (env : Environment) (root : Name) (allowWitness : Bool) (c : Name) : Bool :=
  let mods := env.header.moduleNames
  match env.const2ModIdx.get? c with
  | some idx =>
    if h : idx.toNat < mods.size then
      let m := mods[idx]
      root.isPrefixOf m && (allowWitness || !witnessModules.contains m)
    else
      false
  | none => false

private def isAutoGenerated (env : Environment) (declName : Name) : Bool :=
  let s := declName.toString
  declName.isInternalDetail ||
    env.isProjectionFn declName ||
    s.endsWith ".inj" ||
    s.endsWith ".injEq" ||
    s.endsWith ".sizeOf_spec" ||
    s.endsWith ".congr_simp" ||
    s.endsWith ".noConfusion" ||
    s.endsWith ".noConfusionType" ||
    s.endsWith ".recOn" ||
    s.endsWith ".casesOn" ||
    s.endsWith ".ctorIdx" ||
    s.endsWith ".toCtorIdx"

private def classifyConst (env : Environment) (c : Name) : MetaM (String × Option Name) := do
  if c.getRoot == `Classical then
    return ("other", none)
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

/-- Recursively check whether a local constant depends on `BoundedSystem` in its type or body. -/
private partial def localConstMentionsSystem (env : Environment) (root : Name)
    (visited : NameSet) (c : Name) : Bool × NameSet :=
  if c == `BoundedSystem || (`BoundedSystem).isPrefixOf c then
    (true, visited)
  else if visited.contains c then
    (false, visited)
  else
    let visited := visited.insert c
    if !isLocalTo env root true c then
      (false, visited)
    else
      match env.find? c with
      | none => (false, visited)
      | some info =>
        let used := info.type.getUsedConstants ++
          match info with
          | .defnInfo d => d.value.getUsedConstants
          | _ => #[]
        used.foldl (init := (false, visited)) fun (hit, vis) u =>
          if hit then (true, vis)
          else localConstMentionsSystem env root vis u

/-- Meta-audit verifying every whitelist contains zero `Classical.*` constants and zero local
library constants (except `BoundedSystem` and `BoundedSystem.Alg` in system-theorem whitelists). -/
private def auditWhitelistSelf (env : Environment) (root : Name) : MetaM Unit := do
  let mut bad : Array (String × Name × String) := #[]
  let checkPure (label : String) (s : NameSet) (allowSys : Bool) :
      Array (String × Name × String) :=
    s.toList.foldl (init := #[]) fun acc c =>
      if !env.contains c then
        acc.push (label, c, "unknown constant in environment")
      else if c.getRoot == `Classical then
        acc.push (label, c, "choice/classical constant forbidden")
      else if allowSys && (c == `BoundedSystem || c == `BoundedSystem.Alg) then
        acc
      else if (`BoundedSystem).isPrefixOf c || isLocalTo env root true c then
        acc.push (label, c, "local constant forbidden in whitelist")
      else
        acc
  bad := bad ++ checkPure "allowedSystemHypConstants" allowedSystemHypConstants true
  bad := bad ++ checkPure "allowedSystemNestedConstants" allowedSystemNestedConstants true
  bad := bad ++ checkPure "allowedExternalHypConstants" allowedExternalHypConstants false
  bad := bad ++ checkPure "allowedDefExternalConstants" allowedDefExternalConstants false
  bad := bad ++ checkPure "allowedWitnessConstantsExtra" allowedWitnessConstantsExtra false
  bad := bad ++ checkPure "allowedSystemHypClasses" allowedSystemHypClasses false
  bad := bad ++ checkPure "allowedSystemNestedClasses" allowedSystemNestedClasses false
  bad := bad ++ checkPure "allowedExternalHypClasses" allowedExternalHypClasses false
  bad := bad ++ checkPure "allowedDefClassesExtra" allowedDefClassesExtra false
  bad := bad ++ checkPure "allowedWitnessClassesExtra" allowedWitnessClassesExtra false
  unless bad.isEmpty do
    let listing := String.intercalate "\n"
      (bad.toList.map fun (lbl, c, msg) => s!"  [{lbl}] {c}: {msg}")
    throwError m!"hypothesis audit `{root}`: whitelist meta-audit failed:\n{listing}"

/-- Collect constants in `e` outside `(okClasses, okConsts)`, recording used whitelisted classes
and constants. When `skipPureLocal` is true, local constants are skipped only if they have zero
recursive dependence on `BoundedSystem`. -/
private def inspectConsts (env : Environment) (root : Name)
    (skipPureLocal allowWitness : Bool) (okClasses okConsts : NameSet) (e : Expr) :
    MetaM (List Name × NameSet × NameSet) := do
  let mut bad : Array Name := #[]
  let mut usedCls : NameSet := ∅
  let mut usedCst : NameSet := ∅
  for c in e.getUsedConstants do
    if skipPureLocal && isLocalTo env root allowWitness c then
      if !allowWitness && (localConstMentionsSystem env root ∅ c).1 then
        bad := bad.push c
      continue
    let (kind, cls?) ← classifyConst env c
    match kind, cls? with
    | "proof", _ => pure ()
    | "class", some cl | "classProj", some cl | "instance", some cl =>
      if okClasses.contains cl then
        usedCls := usedCls.insert cl
      else
        bad := bad.push cl
    | _, _ =>
      if okConsts.contains c then
        usedCst := usedCst.insert c
      else
        bad := bad.push c
  pure (bad.toList.eraseDups, usedCls, usedCst)

/-- Split top-level conjunctions `p ∧ q` so system-only constraints cannot hide inside `And`. -/
private partial def splitConjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then
    splitConjuncts (e.getArg! 0) ++ splitConjuncts (e.getArg! 1)
  else
    [e]

/-- Recursively check nested `And`, `Iff`, `Or`, `Not`, `Exists`, `ExistsUnique`, `let`, and `∀`
conclusions for disallowed hypothesis constants and system-only side constraints. -/
private partial def auditNestedBody (env : Environment) (root modName declName : Name)
    (skipPureLocal allowWitness : Bool) (okClasses okConsts : NameSet)
    (systemIds otherIds : Array FVarId) (e : Expr) :
    MetaM (Array (Name × Name × Name × List Name × String) ×
      Array (Name × Name × Name × String) × NameSet × NameSet) := do
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Iff 2 || e.isAppOfArity ``Or 2 then
    let (b1, s1, uc1, uk1) ← auditNestedBody env root modName declName skipPureLocal allowWitness
      okClasses okConsts systemIds otherIds (e.getArg! 0)
    let (b2, s2, uc2, uk2) ← auditNestedBody env root modName declName skipPureLocal allowWitness
      okClasses okConsts systemIds otherIds (e.getArg! 1)
    pure (b1 ++ b2, s1 ++ s2, uc1.union uc2, uk1.union uk2)
  else if e.isAppOfArity ``Not 1 then
    auditNestedBody env root modName declName skipPureLocal allowWitness okClasses okConsts
      systemIds otherIds (e.getArg! 0)
  else if e.isAppOfArity ``Exists 2 || e.isAppOfArity ``ExistsUnique 2 then
    lambdaTelescope (e.getArg! 1) fun fvars body => do
      let mut oIds := otherIds
      for fv in fvars do
        oIds := oIds.push fv.fvarId!
      auditNestedBody env root modName declName skipPureLocal allowWitness okClasses okConsts
        systemIds oIds body
  else if let .letE n t v b _ := e then
    withLetDecl n t v fun fv => do
      let oIds := otherIds.push fv.fvarId!
      auditNestedBody env root modName declName skipPureLocal allowWitness okClasses okConsts
        systemIds oIds (b.instantiate1 fv)
  else if e.isForall then
    forallTelescope e fun fvars body => do
      let mut hypCount := fvars.size
      if body.isConstOf ``False && fvars.size > 0 then
        let lastTy ← inferType fvars[fvars.size - 1]!
        if ← isProp lastTy then
          hypCount := fvars.size - 1
      let mut oIds := otherIds
      for i in [:hypCount] do
        let fv := fvars[i]!
        let ty ← inferType fv
        if !(← isProp ty) then
          oIds := oIds.push fv.fvarId!
      let mut badAcc : Array (Name × Name × Name × List Name × String) := #[]
      let mut sideAcc : Array (Name × Name × Name × String) := #[]
      let mut uCls : NameSet := ∅
      let mut uCst : NameSet := ∅
      for i in [:hypCount] do
        let fv := fvars[i]!
        let decl ← fv.fvarId!.getDecl
        let ty ← inferType fv
        let isPropHyp ← isProp ty
        let (bad, c1, k1) ← inspectConsts env root skipPureLocal allowWitness okClasses okConsts ty
        uCls := uCls.union c1
        uCst := uCst.union k1
        if !bad.isEmpty then
          let rendered ← ppExpr ty
          badAcc := badAcc.push (modName, declName, decl.userName, bad, s!"{rendered}")
        if isPropHyp && !systemIds.isEmpty then
          for c in splitConjuncts ty do
            if dependsOnAny c systemIds && !dependsOnAny c oIds && bad.isEmpty then
              let rendered ← ppExpr c
              sideAcc := sideAcc.push (modName, declName, decl.userName, s!"{rendered}")
      let (bTail, sTail, cTail, kTail) ← auditNestedBody env root modName declName skipPureLocal
        allowWitness okClasses okConsts systemIds oIds body
      pure (badAcc ++ bTail, sideAcc ++ sTail, uCls.union cTail, uCst.union kTail)
  else
    pure (#[], #[], ∅, ∅)

private def isAllowedAtomHead (allowDep : Bool) (ty : Expr) : Bool :=
  match typeHeadName? ty with
  | some n =>
    allowedExternalDataHeads.contains n || (allowDep && allowedDependentDataHeads.contains n)
  | none => false

private partial def isAllowedArrow (allowDep : Bool) (ty : Expr) : MetaM Bool := do
  forallTelescope ty fun fvars body => do
    if fvars.isEmpty then
      pure (isAllowedAtomHead allowDep body)
    else
      for fv in fvars do
        let dom ← inferType fv
        if !(isAllowedAtomHead allowDep dom) then
          return false
      pure (isAllowedAtomHead allowDep body)

private def isAllowedDependentData (declName : Name) (ty : Expr) : MetaM Bool := do
  if ty.isForall then
    if allowedDependentFuncTheorems.contains declName then
      isAllowedArrow true ty
    else
      pure false
  else
    match typeHeadName? ty with
    | some n => pure (allowedDependentDataHeads.contains n)
    | none => pure false

private def isAllowedExternalData (declName : Name) (ty : Expr) : MetaM Bool := do
  if ty.isForall then
    isAllowedArrow false ty
  else if ty.isSort then
    pure (allowedExternalTypeTheorems.contains declName)
  else
    match typeHeadName? ty with
    | some n => pure (allowedExternalDataHeads.contains n)
    | none => pure false

/-- Whitelist audit over every theorem and definition in modules prefixed by `root`, including a
dead-entry check ensuring every entry in every whitelist is strictly forced by Lean. -/
def auditHypotheses (root : Name) : MetaM Unit := do
  let env ← getEnv
  auditWhitelistSelf env root
  let mods := env.header.moduleNames
  let mut checkedSysThms : Nat := 0
  let mut checkedExtThms : Nat := 0
  let mut checkedDefs : Nat := 0
  let mut checkedPreds : Nat := 0
  let mut multiSystemHits : Array (Name × Name × Nat) := #[]
  let mut disallowedHypHits : Array (Name × Name × Name × List Name × String) := #[]
  let mut disallowedPredHits : Array (Name × Name × List Name) := #[]
  let mut disallowedDefHits : Array (Name × Name × List Name) := #[]
  let mut systemSideHyps : Array (Name × Name × Name × String) := #[]
  let mut dependentData : Array (Name × Name × Name × String) := #[]
  let mut externalData : Array (Name × Name × Name × String) := #[]
  let mut chosenSystemDataHits : Array (Name × Name × String) := #[]
  let mut extraInductHits : Array (Name × Name) := #[]
  let mut opaqueHits : Array (Name × Name) := #[]

  let mut usedSysTopCls : NameSet := ∅
  let mut usedSysTopCst : NameSet := ∅
  let mut usedSysNestCls : NameSet := ∅
  let mut usedSysNestCst : NameSet := ∅
  let mut usedExtHypCls : NameSet := ∅
  let mut usedExtHypCst : NameSet := ∅
  let mut usedDefCls : NameSet := ∅
  let mut usedDefCst : NameSet := ∅
  let mut usedWitCls : NameSet := ∅
  let mut usedWitCst : NameSet := ∅

  let defClasses := allowedExternalHypClasses.union allowedDefClassesExtra
  let witClasses := defClasses.union allowedWitnessClassesExtra
  let witConsts :=
    (allowedSystemHypConstants.union allowedExternalHypConstants).union
      (allowedDefExternalConstants.union allowedWitnessConstantsExtra)

  for (declName, idx) in env.const2ModIdx.toList do
    if h : idx.toNat < mods.size then
      let modName := mods[idx]
      if root.isPrefixOf modName && !isAutoGenerated env declName then
        let isWitness := witnessModules.contains modName
        let (extraCls, extraConsts) := allowedSpecialExtra declName

        match env.find? declName with
        | some (.defnInfo info) =>
          let (isDataDef, isPredDef, isTypeDef) ← forallTelescope info.type fun _ body => do
            pure (!(← isProp body) && !body.isSort, body == .sort .zero,
              body.isSort && body != .sort .zero)

          if isPredDef then
            checkedPreds := checkedPreds + 1
            let okC := (if isWitness then witClasses else allowedExternalHypClasses).union extraCls
            let okK := (if isWitness then witConsts else allowedExternalHypConstants).union
              extraConsts
            let (badPred, uC, uK) ← inspectConsts env root true isWitness okC okK info.value
            if isWitness then
              usedWitCls := usedWitCls.union uC; usedWitCst := usedWitCst.union uK
            else
              usedExtHypCls := usedExtHypCls.union uC; usedExtHypCst := usedExtHypCst.union uK
            unless badPred.isEmpty do
              disallowedPredHits := disallowedPredHits.push (modName, declName, badPred)

          if isDataDef || isTypeDef then
            let okC := if isWitness then witClasses else defClasses
            let okK := if isWitness then witConsts else allowedDefExternalConstants
            let (badDef, uC, uK) ← inspectConsts env root true isWitness okC okK info.value
            let (badRet, rC, rK) ← forallTelescope info.type fun _ retBody =>
              inspectConsts env root true isWitness okC okK retBody
            if isWitness then
              usedWitCls := usedWitCls.union uC |>.union rC
              usedWitCst := usedWitCst.union uK |>.union rK
            else
              usedDefCls := usedDefCls.union uC |>.union rC
              usedDefCst := usedDefCst.union uK |>.union rK
            let badAll := (badDef ++ badRet).eraseDups
            unless badAll.isEmpty do
              disallowedDefHits := disallowedDefHits.push (modName, declName, badAll)

            let localChosenData ← forallTelescope info.type fun fvars body => do
              let mut systemIds : Array FVarId := #[]
              let mut hasDepDataArg : Bool := false
              for fv in fvars do
                let ty ← inferType fv
                if ty.isAppOf `BoundedSystem then
                  systemIds := systemIds.push fv.fvarId!
                else if !(← isProp ty) && dependsOnAny ty systemIds then
                  hasDepDataArg := true
              if !systemIds.isEmpty && !hasDepDataArg then
                let rendered ← ppExpr body
                pure #[(modName, declName, s!"{rendered}")]
              else
                pure #[]
            chosenSystemDataHits := chosenSystemDataHits ++ localChosenData

          if !isPrivateName declName then
            checkedDefs := checkedDefs + 1
            let okC := (if isWitness then witClasses else allowedExternalHypClasses).union extraCls
            let okK := (if isWitness then witConsts else allowedExternalHypConstants).union
              extraConsts
            let (sysCount, localBad, localSide, localDep, uC, uK) ←
              forallTelescope info.type fun fvars _ => do
                let mut systemIds : Array FVarId := #[]
                let mut otherIds : Array FVarId := #[]
                let mut depAcc : Array (Name × Name × Name × String) := #[]
                for fv in fvars do
                  let decl ← fv.fvarId!.getDecl
                  let ty ← inferType fv
                  let isSys := ty.isAppOf `BoundedSystem
                  if isSys then
                    systemIds := systemIds.push fv.fvarId!
                  else if !(← isProp ty) then
                    otherIds := otherIds.push fv.fvarId!
                    if ty.getUsedConstants.contains `BoundedSystem then
                      let rendered ← ppExpr ty
                      depAcc := depAcc.push (modName, declName, decl.userName, s!"{rendered}")
                let mut badAcc : Array (Name × Name × Name × List Name × String) := #[]
                let mut sideAcc : Array (Name × Name × Name × String) := #[]
                let mut accC : NameSet := ∅
                let mut accK : NameSet := ∅
                for fv in fvars do
                  let decl ← fv.fvarId!.getDecl
                  let ty ← inferType fv
                  let isPropHyp ← isProp ty
                  let (bad, c1, k1) ← inspectConsts env root true isWitness okC okK ty
                  accC := accC.union c1; accK := accK.union k1
                  if !bad.isEmpty then
                    let rendered ← ppExpr ty
                    badAcc := badAcc.push (modName, declName, decl.userName, bad, s!"{rendered}")
                  if isPropHyp then
                    for c in splitConjuncts ty do
                      if dependsOnAny c systemIds && !dependsOnAny c otherIds && bad.isEmpty then
                        let rendered ← ppExpr c
                        sideAcc := sideAcc.push (modName, declName, decl.userName, s!"{rendered}")
                pure (systemIds.size, badAcc, sideAcc, depAcc, accC, accK)
            if isWitness then
              usedWitCls := usedWitCls.union uC; usedWitCst := usedWitCst.union uK
            else
              usedExtHypCls := usedExtHypCls.union uC; usedExtHypCst := usedExtHypCst.union uK
            if sysCount > 1 then
              multiSystemHits := multiSystemHits.push (modName, declName, sysCount)
            disallowedHypHits := disallowedHypHits ++ localBad
            systemSideHyps := systemSideHyps ++ localSide
            dependentData := dependentData ++ localDep

        | some (.thmInfo info) =>
          if !isPrivateName declName then
            let (sysCount, localBad, localSide, localDep, localExt, topC, topK, nestC, nestK) ←
              forallTelescope info.type fun fvars body => do
                let mut hypCount := fvars.size
                if body.isConstOf ``False && fvars.size > 0 then
                  let lastTy ← inferType fvars[fvars.size - 1]!
                  if ← isProp lastTy then
                    hypCount := fvars.size - 1

                let mut systemFVars : Array Expr := #[]
                let mut systemIds : Array FVarId := #[]
                let mut otherIds : Array FVarId := #[]
                let mut depAcc : Array (Name × Name × Name × String) := #[]
                for i in [:hypCount] do
                  let fv := fvars[i]!
                  let decl ← fv.fvarId!.getDecl
                  let ty ← inferType fv
                  let isSys := ty.isAppOf `BoundedSystem
                  if isSys then
                    systemFVars := systemFVars.push fv
                    systemIds := systemIds.push fv.fvarId!
                  else if !(← isProp ty) then
                    otherIds := otherIds.push fv.fvarId!
                    if ty.getUsedConstants.contains `BoundedSystem then
                      let rendered ← ppExpr ty
                      depAcc := depAcc.push (modName, declName, decl.userName, s!"{rendered}")

                let isSysThm := !systemFVars.isEmpty
                let skipLocal := isWitness || !isSysThm
                let topOkC :=
                  (if isWitness then witClasses
                   else if isSysThm then allowedSystemHypClasses
                   else allowedExternalHypClasses).union extraCls
                let topOkK :=
                  (if isWitness then witConsts
                   else if isSysThm then allowedSystemHypConstants
                   else allowedExternalHypConstants).union extraConsts
                let nestOkC :=
                  (if isWitness then witClasses
                   else if isSysThm then allowedSystemNestedClasses
                   else allowedExternalHypClasses).union extraCls
                let nestOkK :=
                  (if isWitness then witConsts
                   else if isSysThm then allowedSystemNestedConstants
                   else allowedExternalHypConstants).union extraConsts

                let mut dependentIds := systemIds
                let mut badAcc : Array (Name × Name × Name × List Name × String) := #[]
                let mut sideAcc : Array (Name × Name × Name × String) := #[]
                let mut extAcc : Array (Name × Name × Name × String) := #[]
                let mut accTopC : NameSet := ∅
                let mut accTopK : NameSet := ∅

                for i in [:hypCount] do
                  let fv := fvars[i]!
                  let decl ← fv.fvarId!.getDecl
                  let ty ← inferType fv
                  let isSys := ty.isAppOf `BoundedSystem
                  let transitiveSystemDep := dependsOnAny ty dependentIds
                  let isPropHyp ← isProp ty
                  let (bad, c1, k1) ← inspectConsts env root skipLocal isWitness topOkC topOkK ty
                  accTopC := accTopC.union c1; accTopK := accTopK.union k1

                  if !bad.isEmpty then
                    let rendered ← ppExpr ty
                    badAcc := badAcc.push (modName, declName, decl.userName, bad, s!"{rendered}")

                  if isPropHyp then
                    for c in splitConjuncts ty do
                      if dependsOnAny c systemIds && !dependsOnAny c otherIds && bad.isEmpty then
                        let rendered ← ppExpr c
                        sideAcc := sideAcc.push (modName, declName, decl.userName, s!"{rendered}")

                  if transitiveSystemDep && !isPropHyp then
                    if !(← isAllowedDependentData declName ty) then
                      let rendered ← ppExpr ty
                      depAcc := depAcc.push (modName, declName, decl.userName, s!"{rendered}")

                  if isSysThm && !isSys &&
                      !transitiveSystemDep && !isPropHyp && !decl.binderInfo.isInstImplicit then
                    if !(← isAllowedExternalData declName ty) then
                      let rendered ← ppExpr ty
                      extAcc := extAcc.push (modName, declName, decl.userName, s!"{rendered}")

                  if transitiveSystemDep then
                    dependentIds := dependentIds.push fv.fvarId!

                let (nestedBad, nestedSide, accNestC, accNestK) ←
                  auditNestedBody env root modName declName skipLocal isWitness nestOkC nestOkK
                    systemIds otherIds body

                pure (systemFVars.size, badAcc ++ nestedBad, sideAcc ++ nestedSide, depAcc, extAcc,
                  accTopC, accTopK, accNestC, accNestK)

            if isWitness then
              checkedExtThms := checkedExtThms + 1
              usedWitCls := usedWitCls.union topC |>.union nestC
              usedWitCst := usedWitCst.union topK |>.union nestK
            else if sysCount > 0 then
              checkedSysThms := checkedSysThms + 1
              usedSysTopCls := usedSysTopCls.union topC
              usedSysTopCst := usedSysTopCst.union topK
              usedSysNestCls := usedSysNestCls.union nestC
              usedSysNestCst := usedSysNestCst.union nestK
            else
              checkedExtThms := checkedExtThms + 1
              usedExtHypCls := usedExtHypCls.union topC |>.union nestC
              usedExtHypCst := usedExtHypCst.union topK |>.union nestK

            if sysCount > 1 then
              multiSystemHits := multiSystemHits.push (modName, declName, sysCount)
            disallowedHypHits := disallowedHypHits ++ localBad
            systemSideHyps := systemSideHyps ++ localSide
            dependentData := dependentData ++ localDep
            externalData := externalData ++ localExt
        | some (.inductInfo _) =>
          if declName != `BoundedSystem && !isWitness then
            extraInductHits := extraInductHits.push (modName, declName)
        | some (.opaqueInfo _) =>
          opaqueHits := opaqueHits.push (modName, declName)
        | _ => pure ()

  unless extraInductHits.isEmpty do
    let listing := String.intercalate "\n"
      (extraInductHits.toList.map fun (modName, declName) =>
        s!"  ({modName}) {declName} is an unapproved inductive/structure declaration")
    throwError m!"hypothesis audit `{root}`: {extraInductHits.size} extra inductive/structure \
      declaration(s):\n{listing}"

  unless opaqueHits.isEmpty do
    let listing := String.intercalate "\n"
      (opaqueHits.toList.map fun (modName, declName) =>
        s!"  ({modName}) {declName} is an opaque declaration")
    throwError m!"hypothesis audit `{root}`: {opaqueHits.size} opaque declaration(s):\n{listing}"

  unless disallowedDefHits.isEmpty do
    let listing := String.intercalate "\n"
      (disallowedDefHits.toList.map fun (modName, declName, constants) =>
        s!"  ({modName}) {declName} uses non-whitelisted def constant(s): {constants}")
    throwError m!"hypothesis audit `{root}`: {disallowedDefHits.size} definition(s) using \
      non-whitelisted constants:\n{listing}"

  unless disallowedPredHits.isEmpty do
    let listing := String.intercalate "\n"
      (disallowedPredHits.toList.map fun (modName, declName, constants) =>
        s!"  ({modName}) {declName} uses non-whitelisted predicate constant(s): {constants}")
    throwError m!"hypothesis audit `{root}`: {disallowedPredHits.size} predicate(s) using \
      non-whitelisted constants:\n{listing}"

  unless chosenSystemDataHits.isEmpty do
    let listing := String.intercalate "\n"
      (chosenSystemDataHits.toList.map fun (modName, declName, ty) =>
        s!"  ({modName}) {declName} : {ty}")
    throwError m!"hypothesis audit `{root}`: {chosenSystemDataHits.size} system-only data \
      definition(s) without explicit internal arguments:\n{listing}"

  unless multiSystemHits.isEmpty do
    let listing := String.intercalate "\n"
      (multiSystemHits.toList.map fun (modName, declName, n) =>
        s!"  ({modName}) {declName} quantifies over {n} BoundedSystem instances")
    throwError m!"hypothesis audit `{root}`: {multiSystemHits.size} multi-system \
      declaration(s):\n{listing}"

  unless disallowedHypHits.isEmpty do
    let listing := String.intercalate "\n"
      (disallowedHypHits.toList.map fun (modName, declName, binderName, constants, ty) =>
        s!"  ({modName}) {declName} [{binderName}] : {ty}\n      disallowed constants: {constants}")
    throwError m!"hypothesis audit `{root}`: {disallowedHypHits.size} non-whitelisted \
      hypotheses:\n{listing}"

  unless systemSideHyps.isEmpty do
    let listing := String.intercalate "\n"
      (systemSideHyps.toList.map fun (modName, declName, binderName, ty) =>
        s!"  ({modName}) {declName} [{binderName}] : {ty}")
    throwError m!"hypothesis audit `{root}`: {systemSideHyps.size} system-only \
      proposition(s):\n{listing}"

  unless dependentData.isEmpty do
    let listing := String.intercalate "\n"
      (dependentData.toList.map fun (modName, declName, binderName, ty) =>
        s!"  ({modName}) {declName} [{binderName}] : {ty}")
    throwError m!"hypothesis audit `{root}`: {dependentData.size} unclassified \
      system-dependent non-propositional binder(s):\n{listing}"

  unless externalData.isEmpty do
    let listing := String.intercalate "\n"
      (externalData.toList.map fun (modName, declName, binderName, ty) =>
        s!"  ({modName}) {declName} [{binderName}] : {ty}")
    throwError m!"hypothesis audit `{root}`: {externalData.size} unclassified \
      external parameter(s) on BoundedSystem theorem(s):\n{listing}"

  let deadChecks : List (String × NameSet × NameSet) :=
    [ ("allowedSystemHypConstants", allowedSystemHypConstants, usedSysTopCst),
      ("allowedSystemHypClasses", allowedSystemHypClasses, usedSysTopCls),
      ("allowedSystemNestedConstants", allowedSystemNestedConstants, usedSysNestCst),
      ("allowedSystemNestedClasses", allowedSystemNestedClasses, usedSysNestCls),
      ("allowedExternalHypConstants", allowedExternalHypConstants, usedExtHypCst),
      ("allowedExternalHypClasses", allowedExternalHypClasses, usedExtHypCls),
      ("allowedDefExternalConstants", allowedDefExternalConstants, usedDefCst),
      ("allowedDefClassesExtra", allowedDefClassesExtra, usedDefCls),
      ("allowedWitnessConstantsExtra", allowedWitnessConstantsExtra, usedWitCst),
      ("allowedWitnessClassesExtra", allowedWitnessClassesExtra, usedWitCls) ]
  let mut deadHits : Array (String × List Name) := #[]
  for (lbl, declared, used) in deadChecks do
    let unused := declared.toList.filter (!used.contains ·)
    unless unused.isEmpty do
      deadHits := deadHits.push (lbl, unused)
  unless deadHits.isEmpty do
    let listing := String.intercalate "\n"
      (deadHits.toList.map fun (lbl, xs) => s!"  [{lbl}] unused entries: {xs}")
    throwError m!"hypothesis audit `{root}`: dead whitelist entries detected:\n{listing}"

  logInfo m!"hypothesis audit `{root}`: {checkedSysThms} BoundedSystem theorems, \
    {checkedExtThms} pure-C⋆ theorems, {checkedDefs} defs, {checkedPreds} predicates checked, \
    nothing flagged!"

#eval auditHypotheses `BoundedSystem
