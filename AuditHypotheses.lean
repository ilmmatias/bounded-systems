import BoundedSystem
import Lean

open Lean Meta

/-- Sole audited wrapper permitted to call `Classical.choose`, verified to demand `ExistsUnique`. -/
def allowedUniqueChoiceDef : Name :=
  `BoundedSystem.uniqueChoose

/-- Canonical axiom-level non-propositional definitions allowed to depend on `B` without explicit
internal `B.Alg` arguments. -/
def allowedSystemOnlyDataDefs : NameSet :=
  { `BoundedSystem.ctAut }

/-- Whitelist of system-dependent non-propositional data heads allowed in `B`-theorems. -/
def allowedDependentDataHeads : NameSet :=
  { `BoundedSystem.Alg }

/-- Whitelist of non-system-dependent data heads allowed in `B`-theorems. -/
def allowedExternalDataHeads : NameSet :=
  { ``Nat, ``Real, ``Complex, ``Finset }

/-- Whitelist of impossibility theorems that quantify over arbitrary external `Type*`. -/
def allowedExternalTypeTheorems : NameSet :=
  { ``BoundedSystem.not_nonempty_starAlgEquiv_prod }

/-- Whitelist of theorems quantifying over a function on `B.Alg`. -/
def allowedDependentFuncTheorems : NameSet :=
  ∅

/-- Whitelist of algebraic, order, norm, topological, and C⋆-algebra typeclasses permitted in
framework theorem/definition hypotheses and predicate bodies. -/
def allowedHypClasses : NameSet :=
  { `Add, `AddCommGroup, `AddCommMonoid, `AddGroup, `AddGroupWithOne, `AddMonoidWithOne,
    `Algebra, `BoundedOrder, `CStarAlgebra, `CStarRing, `CommCStarAlgebra, `CommSemiring,
    `CompleteLattice, `DFunLike, `DenselyNormedField, `Distrib, `DivInvMonoid, `HAdd, `HDiv,
    `HMul, `HPow, `HSMul, `HSub, `Insert, `InvolutiveStar, `IsClosed, `LE, `LT, `Lattice,
    `Membership, `Min, `Module, `Monoid, `Mul, `MulZeroClass, `NatCast, `Neg, `NegZeroClass,
    `NonAssocRing, `NonAssocSemiring, `NonUnitalCStarAlgebra, `NonUnitalCommCStarAlgebra,
    `NonUnitalCommRing, `NonUnitalNonAssocCommRing, `NonUnitalNonAssocSemiring,
    `NonUnitalNormedRing, `NonUnitalRing, `NonUnitalSeminormedCommRing, `NonUnitalSeminormedRing,
    `NonUnitalSemiring, `Nontrivial, `NontriviallyNormedField, `Norm, `NormedAlgebra, `NormedField,
    `NormedRing, `NormedSpace, `OfNat, `One, `OrderBot, `OrderTop, `PartialOrder, `Pow, `Preorder,
    `PseudoMetricSpace, `Ring, `Semifield, `SemilatticeSup, `SeminormedAddCommGroup,
    `SeminormedCommRing, `SeminormedRing, `Semiring, `SetLike, `Singleton, `Star, `StarAddMonoid,
    `StarModule, `StarOrderedRing, `StarRing, `SubNegMonoid, `SubNegZeroMonoid,
    `SubtractionCommMonoid, `Top, `UniformSpace, `Zero }

/-- Whitelist of non-class, non-proof constants permitted in framework theorem/definition hypotheses
and predicate bodies. -/
def allowedHypConstants : NameSet :=
  { `And, `BoundedSystem, `BoundedSystem.Alg, `BoundedSystem.Dir,
    `BoundedSystem.IsRecursiveSplitting, `BoundedSystem.flipAut, `BoundedSystem.pairTuple,
    `BoundedSystem.signAut, `Commute, `Complex, `Complex.ofReal, `Complex.re,
    `ContinuousLinearMap, `ContinuousLinearMap.funLike, `Disjoint, `Eq, `ExistsUnique,
    `Finset, `Finset.Nonempty, `Finset.range, `Finset.sum, `Iff, `IsCuntzTuple, `IsDensityState,
    `IsDirKSplitting, `IsFaithful, `IsProjection, `IsSelfAdjoint, `LinearMap,
    `LinearMap.instFunLike, `List, `LocalNet, `LocalNet.region, `Nat, `Nat.cast, `Ne, `Not,
    `PositiveLinearMap, `PositiveLinearMap.GNS, `PositiveLinearMap.PreGNS,
    `PositiveLinearMap.instFunLike, `Real, `Real.exp, `RingHom.id, `Set, `StarAlgEquiv,
    `StarAlgEquiv.instFunLike, `StarAlgEquiv.toStarAlgHom, `StarAlgHom, `StarAlgebra.adjoin,
    `StarSubalgebra, `StarSubalgebra.topologicalClosure, `StrongDual, `Submodule,
    `ValidCuntzWord, `algComplement, `algCompletion, `bornProb, `branchingRate, `cuntzSubalgebra,
    `fieldStrength, `instDecidableEqNat, `kAryCausalDist, `kAryCausallyCoupled, `kAryChain,
    `kAryCore, `kAryNet, `kAryProj, `kAryRegionProj, `kFoldCoarseMap, `lipNorm,
    `localizedSubalgebra, `pullbackPosMap, `stateCentralizer, `ymCurrent }

/-- Whitelist of typeclasses permitted inside framework data definition bodies. -/
def allowedDefClasses : NameSet :=
  allowedHypClasses.union
    { `AddCommMagma, `AddCommSemigroup, `CompleteLinearOrder, `ConditionallyCompleteLinearOrder,
      `ConditionallyCompleteLinearOrderBot, `ConditionallyCompletePartialOrder,
      `ConditionallyCompletePartialOrderSup, `Decidable, `DistribSMul, `EquivLike,
      `InnerProductSpace, `Inv, `MulOne, `MulOneClass, `MulZeroOneClass, `NonUnitalNonAssocRing,
      `NormedAddCommGroup, `RCLike, `SMul, `Sub, `TopologicalSpace }

/-- Whitelist of external non-class, non-proof constants permitted inside framework data definition
bodies (notably excluding `Classical.choose` and all other choice primitives). -/
def allowedDefExternalConstants : NameSet :=
  { `AddHom.mk, `AlgHom.toLinearMap, `And, `Complex, `Complex.I, `Complex.ofReal, `Complex.re,
    `ContinuousLinearMap, `ContinuousLinearMap.comp, `ContinuousLinearMap.completion,
    `ContinuousLinearMap.flip, `ContinuousLinearMap.funLike, `ContinuousLinearMap.mul,
    `ContinuousLinearMap.toLinearMap, `ENNReal, `ENNReal.ofReal, `Eq, `Equiv.mk,
    `EquivLike.toFunLike, `Exists, `ExistsUnique, `Finset, `Finset.filter, `Finset.image,
    `Finset.range, `Finset.sum, `IsSelfAdjoint, `LinearEquiv, `LinearEquiv.mk,
    `LinearEquiv.toLinearMap, `LinearIsometry.mk, `LinearIsometry.toContinuousLinearMap,
    `LinearIsometryEquiv.mk, `LinearMap, `LinearMap.comp, `LinearMap.instFunLike, `LinearMap.mk,
    `LinearMap.mkContinuous, `List, `List.brecOn, `Nat, `Nat.brecOn, `Nat.cast, `Ne,
    `NormedSpace.exp, `Not, `Or, `PositiveLinearMap, `PositiveLinearMap.GNS,
    `PositiveLinearMap.PreGNS, `PositiveLinearMap.gnsStarAlgHom, `PositiveLinearMap.instFunLike,
    `PositiveLinearMap.mk, `PositiveLinearMap.ofPreGNS, `PositiveLinearMap.toLinearMap,
    `PositiveLinearMap.toPreGNS, `Real, `Real.log, `RingEquiv.mk, `RingHom.id, `Set, `Set.Iio,
    `Set.centralizer, `Set.image, `Set.ofPred, `StarAlgEquiv, `StarAlgEquiv.instFunLike,
    `StarAlgEquiv.mk, `StarAlgEquiv.symm, `StarAlgEquiv.toStarAlgHom, `StarAlgEquiv.trans,
    `StarAlgHom, `StarAlgHom.instFunLike, `StarAlgHom.toAlgHom, `StarAlgebra.adjoin,
    `StarRingEquiv.mk, `StarSubalgebra, `StarSubalgebra.map, `StarSubalgebra.mk,
    `StarSubalgebra.topologicalClosure, `StrongDual, `Subalgebra.mk, `Submonoid.mk,
    `Subsemigroup.mk, `Subsemiring.mk, `UniformSpace.Completion, `UniformSpace.Completion.coe',
    `iSup, `instDecidableEqNat, `ite }

/-- Concrete model and counterexample modules allowed to reference `ℓ²` witness constructors. -/
def witnessModules : NameSet :=
  { `BoundedSystem.CuntzModel, `BoundedSystem.AxiomNecessity }

/-- Additional classes permitted inside concrete witness / counterexample modules. -/
def allowedWitnessClasses : NameSet :=
  { `AddCommMonoidWithOne, `AddMonoid, `AddSubmonoidClass, `AddZero, `AddZeroClass, `BEq,
    `CommRing, `DistribSMul, `DivisionRing, `Field, `HMod, `InfSet, `Inner, `InnerProductSpace,
    `IsTopologicalAddGroup, `Mod, `NormedAddCommGroup, `NormedCommRing, `RCLike, `SMul,
    `SMulZeroClass, `SubsemiringClass, `TopologicalSpace }

/-- Additional constants permitted in concrete witness / counterexample hypotheses and defs
(still excluding all choice primitives). -/
def allowedWitnessConstants : NameSet :=
  { `AddSubgroup, `Bool, `Bool.false, `Bool.not, `Bool.true, `Bool.xor, `BoundedSystem.CuntzAlg,
    `BoundedSystem.CuntzHilb, `BoundedSystem.CuntzIdx, `BoundedSystem.CuntzOp,
    `BoundedSystem.cuntzBasis, `BoundedSystem.cuntzDir, `BoundedSystem.cuntzRoot,
    `BoundedSystem.cuntzS1, `BoundedSystem.cuntzS1Alg, `BoundedSystem.cuntzS2,
    `BoundedSystem.cuntzS2Alg, `BoundedSystem.cuntzSubalg, `BoundedSystem.cuntzUpper, `ENNReal,
    `Function.Injective, `LinearIsometry, `List.cons, `List.foldr, `List.getLast?, `List.length,
    `List.map, `List.nil, `Option, `Option.some, `OrthogonalFamily,
    `OrthogonalFamily.linearIsometry, `PreLp, `Prod, `Prod.fst, `Prod.mk, `Prod.snd, `Submodule,
    `Subtype, `Subtype.instDecidableEq, `Subtype.mk, `Subtype.val, `Unit, `dite, `id,
    `inferInstance, `instDecidableEqBool, `instDecidableEqList, `instDecidableEqProd, `lp,
    `lp.single }

/-- Explicit finite-dimensional counterexample and matrix-contrast theorems permitted to mention
`FiniteDimensional` or finite `Matrix` types in their hypotheses. -/
def allowedFiniteContrastExtra (declName : Name) : NameSet × NameSet :=
  if declName == `BoundedSystem.not_exists_cuntz_splitting_of_finiteDimensional then
    ({}, { `FiniteDimensional })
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

/-- Collect constants in `e` outside `(okClasses, okConsts)`, skipping proof terms and (when
`skipLocal` is set) declarations local to `root` (and outside `witnessModules` unless
`allowWitness` is true). -/
private def findDisallowedConsts (env : Environment) (root : Name) (skipLocal allowWitness : Bool)
    (okClasses okConsts : NameSet) (e : Expr) : MetaM (List Name) := do
  let mut bad : Array Name := #[]
  for c in e.getUsedConstants do
    if skipLocal && isLocalTo env root allowWitness c then
      continue
    let (kind, cls?) ← classifyConst env c
    match kind, cls? with
    | "proof", _ => pure ()
    | "class", some cl | "classProj", some cl | "instance", some cl =>
      unless okClasses.contains cl do
        bad := bad.push cl
    | _, _ =>
      unless okConsts.contains c do
        bad := bad.push c
  pure bad.toList.eraseDups

/-- Split top-level conjunctions `p ∧ q` so system-only constraints cannot hide inside `And`. -/
private partial def splitConjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then
    splitConjuncts (e.getArg! 0) ++ splitConjuncts (e.getArg! 1)
  else
    [e]

/-- Recursively check nested `And`, `Exists`, and `∀` conclusions for disallowed hypothesis
constants and system-only side constraints. -/
private partial def auditNestedBody (env : Environment) (root modName declName : Name)
    (okClasses okConsts : NameSet) (systemIds otherIds : Array FVarId) (e : Expr) :
    MetaM (Array (Name × Name × Name × List Name × String) ×
      Array (Name × Name × Name × String)) := do
  if e.isAppOfArity ``And 2 then
    let (b1, s1) ← auditNestedBody env root modName declName okClasses okConsts systemIds otherIds
      (e.getArg! 0)
    let (b2, s2) ← auditNestedBody env root modName declName okClasses okConsts systemIds otherIds
      (e.getArg! 1)
    pure (b1 ++ b2, s1 ++ s2)
  else if e.isAppOfArity ``Exists 2 then
    lambdaTelescope (e.getArg! 1) fun fvars body => do
      let mut oIds := otherIds
      for fv in fvars do
        oIds := oIds.push fv.fvarId!
      auditNestedBody env root modName declName okClasses okConsts systemIds oIds body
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
      for i in [:hypCount] do
        let fv := fvars[i]!
        let decl ← fv.fvarId!.getDecl
        let ty ← inferType fv
        let isPropHyp ← isProp ty
        let bad ← findDisallowedConsts env root false false okClasses okConsts ty
        if !bad.isEmpty then
          let rendered ← ppExpr ty
          badAcc := badAcc.push (modName, declName, decl.userName, bad, s!"{rendered}")
        if isPropHyp && !systemIds.isEmpty then
          for c in splitConjuncts ty do
            if dependsOnAny c systemIds && !dependsOnAny c oIds && bad.isEmpty then
              let rendered ← ppExpr c
              sideAcc := sideAcc.push (modName, declName, decl.userName, s!"{rendered}")
      let (bTail, sTail) ← auditNestedBody env root modName declName okClasses okConsts
        systemIds oIds body
      pure (badAcc ++ bTail, sideAcc ++ sTail)
  else
    pure (#[], #[])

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

/-- Whitelist audit over every theorem and definition in modules prefixed by `root`. -/
def auditHypotheses (root : Name) : MetaM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut checkedThms : Nat := 0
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

  for (declName, idx) in env.const2ModIdx.toList do
    if h : idx.toNat < mods.size then
      let modName := mods[idx]
      if root.isPrefixOf modName && !isAutoGenerated env declName then
        let isWitness := witnessModules.contains modName
        let (extraCls, extraConsts) := allowedFiniteContrastExtra declName
        let hypClasses :=
          (if isWitness then allowedHypClasses.union allowedWitnessClasses else allowedHypClasses)
            |>.union extraCls
        let hypConsts :=
          (if isWitness then allowedHypConstants.union allowedWitnessConstants
            else allowedHypConstants).union extraConsts
        let defClasses :=
          if isWitness then allowedDefClasses.union allowedWitnessClasses else allowedDefClasses
        let defConsts :=
          if isWitness then allowedDefExternalConstants.union allowedWitnessConstants
          else allowedDefExternalConstants

        match env.find? declName with
        | some (.defnInfo info) =>
          let (isDataDef, isPredDef) ← forallTelescope info.type fun _ body => do
            pure (!(← isProp body) && !body.isSort, body == .sort .zero)

          if isPredDef then
            checkedPreds := checkedPreds + 1
            let badPred ← findDisallowedConsts env root false isWitness hypClasses hypConsts
              info.value
            unless badPred.isEmpty do
              disallowedPredHits := disallowedPredHits.push (modName, declName, badPred)

          if isDataDef then
            if declName == allowedUniqueChoiceDef then
              unless info.type.getUsedConstants.contains ``ExistsUnique do
                disallowedDefHits := disallowedDefHits.push (modName, declName, [``ExistsUnique])
              let badChoiceBody ← findDisallowedConsts env root true isWitness defClasses
                (defConsts.insert ``Classical.choose) info.value
              unless badChoiceBody.isEmpty do
                disallowedDefHits := disallowedDefHits.push (modName, declName, badChoiceBody)
            else
              let badDef ← findDisallowedConsts env root true isWitness defClasses defConsts
                info.value
              unless badDef.isEmpty do
                disallowedDefHits := disallowedDefHits.push (modName, declName, badDef)

            let localChosenData ← forallTelescope info.type fun fvars body => do
              let mut systemIds : Array FVarId := #[]
              let mut hasDepDataArg : Bool := false
              for fv in fvars do
                let ty ← inferType fv
                if ty.isAppOf `BoundedSystem then
                  systemIds := systemIds.push fv.fvarId!
                else if !(← isProp ty) && dependsOnAny ty systemIds then
                  hasDepDataArg := true
              if !systemIds.isEmpty && !hasDepDataArg &&
                  !allowedSystemOnlyDataDefs.contains declName then
                let rendered ← ppExpr body
                pure #[(modName, declName, s!"{rendered}")]
              else
                pure #[]
            chosenSystemDataHits := chosenSystemDataHits ++ localChosenData

          if !isPrivateName declName then
            checkedDefs := checkedDefs + 1
            let (sysCount, localBad, localSide, localDep) ←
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
                for fv in fvars do
                  let decl ← fv.fvarId!.getDecl
                  let ty ← inferType fv
                  let isPropHyp ← isProp ty
                  let bad ← findDisallowedConsts env root false isWitness hypClasses hypConsts ty
                  if !bad.isEmpty then
                    let rendered ← ppExpr ty
                    badAcc := badAcc.push (modName, declName, decl.userName, bad, s!"{rendered}")
                  if isPropHyp then
                    for c in splitConjuncts ty do
                      if dependsOnAny c systemIds && !dependsOnAny c otherIds && bad.isEmpty then
                        let rendered ← ppExpr c
                        sideAcc := sideAcc.push (modName, declName, decl.userName, s!"{rendered}")
                pure (systemIds.size, badAcc, sideAcc, depAcc)
            if sysCount > 1 then
              multiSystemHits := multiSystemHits.push (modName, declName, sysCount)
            disallowedHypHits := disallowedHypHits ++ localBad
            systemSideHyps := systemSideHyps ++ localSide
            dependentData := dependentData ++ localDep

        | some (.thmInfo info) =>
          if !isPrivateName declName then
            checkedThms := checkedThms + 1
            let (sysCount, localBad, localSide, localDep, localExt) ←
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

                let mut dependentIds := systemIds
                let mut badAcc : Array (Name × Name × Name × List Name × String) := #[]
                let mut sideAcc : Array (Name × Name × Name × String) := #[]
                let mut extAcc : Array (Name × Name × Name × String) := #[]

                for i in [:hypCount] do
                  let fv := fvars[i]!
                  let decl ← fv.fvarId!.getDecl
                  let ty ← inferType fv
                  let isSys := ty.isAppOf `BoundedSystem
                  let transitiveSystemDep := dependsOnAny ty dependentIds
                  let isPropHyp ← isProp ty
                  let bad ← findDisallowedConsts env root false isWitness hypClasses hypConsts ty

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

                  if !systemFVars.isEmpty && !isSys &&
                      !transitiveSystemDep && !isPropHyp && !decl.binderInfo.isInstImplicit then
                    if !(← isAllowedExternalData declName ty) then
                      let rendered ← ppExpr ty
                      extAcc := extAcc.push (modName, declName, decl.userName, s!"{rendered}")

                  if transitiveSystemDep then
                    dependentIds := dependentIds.push fv.fvarId!

                let (nestedBad, nestedSide) ← auditNestedBody env root modName declName
                  hypClasses hypConsts systemIds otherIds body

                pure (systemFVars.size, badAcc ++ nestedBad, sideAcc ++ nestedSide, depAcc, extAcc)

            if sysCount > 1 then
              multiSystemHits := multiSystemHits.push (modName, declName, sysCount)
            disallowedHypHits := disallowedHypHits ++ localBad
            systemSideHyps := systemSideHyps ++ localSide
            dependentData := dependentData ++ localDep
            externalData := externalData ++ localExt
        | _ => pure ()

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

  logInfo m!"whitelist audit `{root}`: {checkedThms} theorems, {checkedDefs} defs, & \
    {checkedPreds} predicates checked; 0 non-whitelisted def/pred/hyp constants, \
    0 system-only data defs, 0 multi-system decls, 0 system-only prop hyps, \
    0 unclassified binders"

#eval auditHypotheses `BoundedSystem
