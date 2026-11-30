import BoundedSystem
import Lean

open Lean Meta

/-- Constants that are suspicious when they occur in a hypothesis depending on a
`BoundedSystem`. -/
def forbiddenHypConstants : NameSet :=
  {``IsNilpotent, ``FiniteDimensional, ``Fintype, ``Finite}

/-- Deliberate regime-split theorem/binder pairs in the current development. -/
def allowedRegimeBinders : List (Name × Name × List Name) :=
  [ (`BoundedSystem.fwd_sq_eq_zero_or_norm_fwd_sq_eq_of_commute_proj,
      `hcomm, [``Commute, `BoundedSystem.sourceProj, `BoundedSystem.targetProj]),
    (`BoundedSystem.not_commute_proj_of_norm_fwd_sq_lt,
      `h2, [`BoundedSystem.fwd, ``Eq]),
    (`BoundedSystem.not_commute_proj_of_norm_fwd_sq_lt,
      `hlt, [`BoundedSystem.fwd, ``LT.lt]) ]

/-- Standard data types used to quantify over mathematical objects associated with a
`BoundedSystem` (handle this with care, we should probably always try to minimize it as much as
possible). -/
def safeDependentDataHeads : NameSet :=
  { `BoundedSystem.Alg, `BoundedSystem.FaithfulTracialState, `BoundedSystem.LocalNet,
    `BoundedSystem.AlgebraEmbedding, `BoundedSystem.HilbertRep, `PositiveLinearMap,
    `PositiveLinearMap.GNS, `StarSubalgebra, `StarAlgHom, `StarAlgEquiv, `AlgEquiv, `LinearMap,
    `LinearEquiv, `ContinuousLinearMap, `ContinuousLinearEquiv, `LinearIsometry,
    `LinearIsometryEquiv, `Matrix, `EuclideanSpace, `Set, `Finset, `Multiset, `Array, `List,
    `Finsupp, `CStarAlgebra, `PartialOrder, `StarOrderedRing, `Nontrivial, `Subtype }

private def dependsOnAny (e : Expr) (ids : Array FVarId) : Bool :=
  ids.any fun id => e.containsFVar id

private def typeHeadName? (e : Expr) : Option Name :=
  e.getAppFn.constName?

private def hasAllConstants (e : Expr) (required : List Name) : Bool :=
  let used := e.getUsedConstants
  required.all fun n => used.contains n

/-- Check whether an expression is one of the standard depth-1 / depth-2 regime predicates
(`B.fwd = 0`, `B.fwd ≠ 0`, `B.fwd ^ 2 = 0`, `B.fwd ^ 2 ≠ 0`). -/
private def isSimpleFwdRegime (B : Expr) (e : Expr) : MetaM Bool := do
  let decl ← B.fvarId!.getDecl
  let b := decl.userName.toString
  let rendered := s!"{← ppExpr e}"
  let f := b ++ ".fwd"
  let allowed :=
    [ f ++ " = 0",
      f ++ " ≠ 0",
      f ++ " ^ 2 = 0",
      f ++ " ^ 2 ≠ 0" ]
  pure (allowed.contains rendered)

private def isApprovedRegimeBinder (declName binderName : Name) (ty : Expr) : Bool :=
  allowedRegimeBinders.any fun (n, b, required) =>
    declName == n && binderName == b && hasAllConstants ty required

private def isSafeDependentData (ty : Expr) : Bool :=
  if ty.isForall then
    true
  else
    match typeHeadName? ty with
    | some n => safeDependentDataHeads.contains n
    | none => false

/-- Audit every theorem in modules prefixed by `root`, reporting forbidden constants in hypotheses
depending on a `BoundedSystem` (hard error), unrecognized `Prop` side-conditions depending solely
on `B : BoundedSystem` (warning), and unclassified non-propositional data binders depending on
`B` (warning). -/
def auditHypotheses (root : Name) : MetaM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut checked : Nat := 0
  let mut forbiddenHits : Array (Name × Name × List Name × String) := #[]
  let mut systemSideHyps : Array (Name × Name × String) := #[]
  let mut dependentData : Array (Name × Name × String) := #[]

  for (declName, idx) in env.const2ModIdx.toList do
    if h : idx.toNat < mods.size then
      let modName := mods[idx]
      if root.isPrefixOf modName && !isPrivateName declName && !declName.isInternalDetail then
        if let some (.thmInfo info) := env.find? declName then
          checked := checked + 1
          let (localForbidden, localSide, localData) ←
            forallTelescope info.type fun fvars body => do
              let mut hypCount := fvars.size
              if body.isConstOf ``False && fvars.size > 0 then
                let lastTy ← inferType fvars[fvars.size - 1]!
                if ← isProp lastTy then
                  hypCount := fvars.size - 1

              let mut systemFVars : Array Expr := #[]
              let mut systemIds : Array FVarId := #[]
              let mut otherIds : Array FVarId := #[]
              for i in [:hypCount] do
                let fv := fvars[i]!
                let ty ← inferType fv
                if ty.isAppOf `BoundedSystem then
                  systemFVars := systemFVars.push fv
                  systemIds := systemIds.push fv.fvarId!
                else if !(← isProp ty) then
                  otherIds := otherIds.push fv.fvarId!

              let mut dependentIds := systemIds
              let mut badAcc : Array (Name × Name × List Name × String) := #[]
              let mut sideAcc : Array (Name × Name × String) := #[]
              let mut dataAcc : Array (Name × Name × String) := #[]

              for i in [:hypCount] do
                let fv := fvars[i]!
                let decl ← fv.fvarId!.getDecl
                let ty ← inferType fv
                let directSystemDep := dependsOnAny ty systemIds
                let transitiveSystemDep := dependsOnAny ty dependentIds
                let usesOther := dependsOnAny ty otherIds
                let isPropHyp ← isProp ty
                let used := ty.getUsedConstants
                let bad := (used.filter forbiddenHypConstants.contains).toList.eraseDups

                if directSystemDep && !bad.isEmpty then
                  let rendered ← ppExpr ty
                  badAcc := badAcc.push (declName, decl.userName, bad, s!"{rendered}")

                if isPropHyp && directSystemDep && !usesOther then
                  let rendered ← ppExpr ty
                  let simpleRegime ← do
                    let mut found := false
                    for B in systemFVars do
                      if ← isSimpleFwdRegime B ty then
                        found := true
                    pure found
                  let approved := isApprovedRegimeBinder declName decl.userName ty
                  unless simpleRegime || approved || !bad.isEmpty do
                    sideAcc := sideAcc.push (declName, decl.userName, s!"{rendered}")

                if transitiveSystemDep && !isPropHyp && !isSafeDependentData ty then
                  let rendered ← ppExpr ty
                  dataAcc := dataAcc.push (declName, decl.userName, s!"{rendered}")

                if transitiveSystemDep then
                  dependentIds := dependentIds.push fv.fvarId!

              pure (badAcc, sideAcc, dataAcc)

          forbiddenHits := forbiddenHits ++ localForbidden
          systemSideHyps := systemSideHyps ++ localSide
          dependentData := dependentData ++ localData

  unless forbiddenHits.isEmpty do
    let listing := String.intercalate "\n"
      (forbiddenHits.toList.map fun (declName, binderName, constants, ty) =>
        s!"  {declName} [{binderName}] : {ty}\n      forbidden constants: {constants}")
    throwError m!"hypothesis audit `{root}`: {forbiddenHits.size} forbidden \
      hypotheses:\n{listing}"

  if systemSideHyps.isEmpty then
    logInfo m!"hypothesis audit `{root}`: {checked} theorems checked; \
      0 suspicious system-only propositions"
  else
    let listing := String.intercalate "\n"
      (systemSideHyps.toList.map fun (declName, binderName, ty) =>
        s!"  {declName} [{binderName}] : {ty}")
    logWarning m!"hypothesis audit `{root}`: {systemSideHyps.size} unrecognized \
      system-only proposition(s) (verify regime split vs. missing axiom):\n{listing}"

  if dependentData.isEmpty then
    logInfo m!"dependent-data audit `{root}`: 0 unclassified system-dependent data binders"
  else
    let listing := String.intercalate "\n"
      (dependentData.toList.map fun (declName, binderName, ty) =>
        s!"  {declName} [{binderName}] : {ty}")
    logWarning m!"dependent-data audit `{root}`: {dependentData.size} unclassified \
      system-dependent non-propositional binder(s):\n{listing}"

#eval auditHypotheses `BoundedSystem
