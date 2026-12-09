import BoundedSystem
import Lean

open Lean Meta

/-- Concrete model and counterexample modules allowed to reference `ℓ²` / `Matrix` witness
constructors. -/
def witnessModules : NameSet :=
  { `BoundedSystem.CuntzModel, `BoundedSystem.AxiomNecessity }

/-- Structural `O₂` C⋆-rigidity engine (`CuntzRigidity`). Only listed `Prop`-valued theorems may be
exported from here. -/
def engineModules : NameSet :=
  { `BoundedSystem.CuntzRigidity }

/-- Allowlist of public theorems permitted in `engineModules`. -/
def allowedEngineDecls : NameSet :=
  { `cuntz_starAlgHom_injective, `cuntz_starAlgHom_norm_map, `existsUnique_cuntz_starAlgEquiv,
    `cuntz_exists_mul_eq_one_of_ne_zero, `cuntz_simple, `exists_cuntz_klein4_auts,
    `exists_cuntz_gaugeAction, `isFaithful_of_two_fold_kms, `exists_two_fold_kms_state }

/-- Allowlist of impossibility and operator theorems with 0 `B.Alg` binders. Every other theorem
must have 1 `B.Alg` binder. -/
def allowedZeroElemTheorems : NameSet :=
  { `opDispersion_one, `invMetricOp_one, `BoundedSystem.genCarreDuChamp_one,
    `BoundedSystem.schurHarmonicExt_reduced, `BoundedSystem.schurHarmonicExt_harmonic,
    `BoundedSystem.schurHarmonicExt_kept, `BoundedSystem.schurProj_conservative, `holoEvol_zero,
    `unitaryEvol_zero, `BoundedSystem.starAlgHom_injective, `opAbs_zero, `opSqrt_one, `opSqrt_zero,
    `BoundedSystem.isEmpty_starAlgHom_complex, `BoundedSystem.opMartinKernel_one,
    `BoundedSystem.levySubordGen_one, `BoundedSystem.levySubordSemigroup_one,
    `BoundedSystem.gaugeCovSubordGen_zero_shift, `BoundedSystem.gaugeCovSubordGen_one,
    `BoundedSystem.gaugeCovSubordSemigroup_one, `BoundedSystem.markovResolvent_one,
    `BoundedSystem.markovResolvent_spec_of_norm_lt, `BoundedSystem.markovSemigroup_one,
    `BoundedSystem.markovSemigroup_zero, `dirPropagator_zero, `rgBeta_id, `rgBeta_eq_zero_iff,
    `rgBeta_comp, `rgBeta_neg, `rgBeta_add, `rgBeta_starAlgHom,
    `BoundedSystem.exists_scale_endomorphism_rg_witness, `BoundedSystem.exists_proper_starAlgHom,
    `BoundedSystem.nontrivial, `BoundedSystem.not_finiteDimensional,
    `BoundedSystem.not_nonempty_starAlgEquiv_prod, `fieldStrength_antisymm,
    `fieldStrength_eq_zero_iff, `fieldStrength_self, `fieldStrength_gauge_cov, `ymCurrent_gauge_cov,
    `rgBeta_eq_neg_fieldStrength, `dyson_schwinger_resolvent_left,
    `dyson_schwinger_resolvent_right }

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

/-- Whitelist of impossibility theorems proving non-finite-dimensionality of `B.Alg`. -/
def allowedFiniteImpossibilityTheorems : NameSet :=
  { ``BoundedSystem.not_finiteDimensional }

/-- Typeclasses allowed in theorem hypotheses and predicate bodies (`OfNat` is gated to `{0, 1}`
by `evalPureNum?`). -/
def allowedHypClasses : NameSet :=
  { `Add, `AddCommGroup, `AddCommMonoid, `AddGroup, `AddGroupWithOne, `AddMonoidWithOne, `Algebra,
    `BoundedOrder, `CStarAlgebra, `CStarRing, `CommCStarAlgebra, `CommSemiring, `CompleteLattice,
    `DFunLike, `DenselyNormedField, `Distrib, `DivInvMonoid, `HAdd, `HMul, `HSMul, `HSub, `Insert,
    `InvolutiveStar, `IsClosed, `IsSemitopologicalRing, `IsSemitopologicalSemiring, `LE, `LT,
    `Lattice, `Membership, `Module, `Monoid, `Mul, `MulZeroClass, `Neg, `NegZeroClass,
    `NonAssocRing, `NonAssocSemiring, `NonUnitalCStarAlgebra, `NonUnitalCommCStarAlgebra,
    `NonUnitalCommRing, `NonUnitalNonAssocCommRing, `NonUnitalNonAssocRing,
    `NonUnitalNonAssocSemiring, `NonUnitalNormedRing, `NonUnitalRing, `NonUnitalSeminormedCommRing,
    `NonUnitalSeminormedRing, `NonUnitalSemiring, `Nontrivial, `NontriviallyNormedField, `Norm,
    `NormedAlgebra, `NormedField, `NormedRing, `NormedSpace, `OfNat, `One, `OrderTop, `PartialOrder,
    `Preorder, `PseudoMetricSpace, `Ring, `Semifield, `SemilatticeSup, `SeminormedAddCommGroup,
    `SeminormedCommRing, `SeminormedRing, `Semiring, `SetLike, `Singleton, `Star, `StarAddMonoid,
    `StarModule, `StarOrderedRing, `StarRing, `Sub, `SubNegMonoid, `SubNegZeroMonoid,
    `SubtractionCommMonoid, `Top, `UniformSpace, `Zero }

/-- Constants allowed in theorem hypotheses and predicate bodies. -/
def allowedHypConstants : NameSet :=
  { `And, `BoundedSystem, `BoundedSystem.Alg, `Commute, `Complex, `Complex.I, `Complex.ofReal,
    `Complex.re, `ContinuousLinearMap, `ContinuousLinearMap.comp, `ContinuousLinearMap.funLike,
    `ContinuousLinearMap.toLinearMap, `Eq, `Iff, `IsSelfAdjoint, `LinearMap, `LinearMap.instFunLike,
    `Ne, `Not, `Real, `RingHom.id, `Set, `StarAlgEquiv, `StarAlgEquiv.instFunLike,
    `StarAlgEquiv.symm, `StarAlgEquiv.toStarAlgHom, `StarAlgHom, `StarAlgHom.instFunLike,
    `StarAlgebra.adjoin, `StrongDual }

/-- Extra typeclasses allowed in data definition bodies and return types. -/
def allowedDefClassesExtra : NameSet :=
  { `AddCommMagma, `AddCommSemigroup, `AddZero, `AddZeroClass, `CompleteLinearOrder,
    `ConditionallyCompleteLinearOrder, `ConditionallyCompleteLinearOrderBot,
    `ConditionallyCompletePartialOrder, `ConditionallyCompletePartialOrderSup, `DistribSMul,
    `DivisionRing, `EquivLike, `Field, `HDiv, `Inner, `InnerProductSpace, `Inv, `IsStarNormal,
    `IsTopologicalDivisionRing, `IsTopologicalRing, `IsometricContinuousFunctionalCalculus,
    `MetricSpace, `MonoidWithZero, `MulOne, `MulOneClass, `MulZeroOneClass,
    `NonUnitalIsometricContinuousFunctionalCalculus, `NormedAddCommGroup, `NormedDivisionRing,
    `RCLike, `SMul, `SMulZeroClass, `TopologicalSpace }

/-- Extra typeclasses allowed in theorem conclusions and `∃` bodies. -/
def allowedConclClassesExtra : NameSet :=
  { `Bot, `CommMonoid, `CommRing, `ConditionallyCompleteLattice, `DistribMulAction, `HasSubset,
    `Inf, `Inter, `IsEmpty, `IsTopologicalAddGroup, `Max, `Min, `MulAction, `OrderBot, `Semigroup,
    `SemigroupAction, `SemilatticeInf, `Sup }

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
    `LinearIsometryEquiv.toLinearIsometry, `LinearMap, `LinearMap.comp, `LinearMap.instFunLike,
    `LinearMap.mk, `LinearMap.mkContinuous, `MonoidHom.mk, `NormedSpace.exp, `OneHom.mk,
    `Real, `Real.log, `Real.sqrt, `Ring.inverse, `RingEquiv.mk, `RingHom.id, `RingHom.mk, `Set,
    `Set.centralizer, `Set.ofPred, `StarAlgEquiv, `StarAlgEquiv.instFunLike, `StarAlgEquiv.mk,
    `StarAlgEquiv.symm, `StarAlgEquiv.toStarAlgHom, `StarAlgHom, `StarAlgHom.instFunLike,
    `StarAlgHom.mk, `StarAlgHom.toAlgHom, `StarRingEquiv.mk, `Submonoid.mk, `Subsemigroup.mk,
    `Subsemiring.mk, `UniformSpace.Completion, `UniformSpace.Completion.coe', `cfc, `iSup }

/-- Extra constants allowed in theorem conclusions, `∃` bodies, and `let` bindings. -/
def allowedConclConstantsExtra : NameSet :=
  { `Complex.im, `Continuous, `DenseRange, `Eq.ndrec, `ExistsUnique, `False, `Function.Injective,
    `Function.Surjective, `LinearIsometry.instFunLike, `Monotone, `Or, `Set.image,
    `StarAlgEquiv.refl, `StarAlgEquiv.trans, `StarAlgHom.comp, `StarAlgHom.id,
    `StarAlgebra.elemental, `StarSubalgebra.map, `True, `abs, `spectrum }

/-- Heads where feeding the same argument twice encodes a square / depth-2 step. -/
def repeatedArgHeads : NameSet :=
{ `ContinuousLinearMap.comp, `ContinuousLinearMap.compL, `ContinuousLinearMap.compCLM,
  `LinearMap.comp, `AlgHom.comp, `StarAlgHom.comp, `RingHom.comp, `MonoidHom.comp,
  `AddMonoidHom.comp, `LinearEquiv.trans, `StarAlgEquiv.trans, `StarRingEquiv.trans,
  `RingEquiv.trans, `Equiv.trans, `Function.comp, `Inner.inner, `inner, `Matrix.dotProduct }

private def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?

private def isProjectModule (m : Name) : Bool :=
  !libraryRoots.contains m.getRoot && m != `AuditProject

private def isProjectConst (env : Environment) (c : Name) : Bool :=
  (moduleOf env c).any isProjectModule

private partial def exprUsesCuntzGen (e : Expr) : Bool :=
  let forbidden : NameSet :=
    { `BoundedSystem.cuntz_gen, `BoundedSystem.rec, `BoundedSystem.casesOn, `BoundedSystem.recOn }
  if e.getUsedConstants.any forbidden.contains then true
  else
    let rec hasCuntzProj : Expr → Bool
      | .proj `BoundedSystem 5 _ => true
      | .proj _ _ s => hasCuntzProj s
      | .app f a => hasCuntzProj f || hasCuntzProj a
      | .lam _ t b _ => hasCuntzProj t || hasCuntzProj b
      | .forallE _ t b _ => hasCuntzProj t || hasCuntzProj b
      | .letE _ t v b _ => hasCuntzProj t || hasCuntzProj v || hasCuntzProj b
      | .mdata _ b => hasCuntzProj b
      | _ => false
    hasCuntzProj e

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
  if s.endsWith ".eq_1" || s.endsWith ".eq_def" || s.endsWith ".congr_simp" then return true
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

private def isElementType (ty : Expr) (sIds : Array FVarId) : Bool :=
  let ty := ty.consumeMData
  if isAlgOf ty sIds then true
  else if (ty.isAppOf `PositiveLinearMap.GNS || ty.isAppOf `PositiveLinearMap.PreGNS) &&
      ty.getAppArgs.size >= 1 then
    isAlgOf ty.getAppArgs[0]! sIds
  else false

private partial def countPropElemBinders (sIds : Array FVarId) (e : Expr) :
    MetaM (Array Name) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Iff 2 || e.isAppOfArity ``Or 2 then
    return (← countPropElemBinders sIds (e.getArg! 0)) ++
           (← countPropElemBinders sIds (e.getArg! 1))
  else if e.isAppOfArity ``Not 1 then
    countPropElemBinders sIds (e.getArg! 0)
  else if e.isAppOfArity ``Exists 2 || e.isAppOfArity ``ExistsUnique 2 then
    lambdaTelescope (e.getArg! 1) fun fvars body => do
      let mut acc : Array Name := #[]
      let mut sIds' := sIds
      for fv in fvars do
        let decl ← fv.fvarId!.getDecl
        let ty ← inferType fv
        if ty.consumeMData.isAppOf `BoundedSystem then
          sIds' := sIds'.push fv.fvarId!
        else if !(← isProp ty) && (← isClass? ty).isNone && isElementType ty sIds' then
          acc := acc.push decl.userName
      let tail ← countPropElemBinders sIds' body
      pure (acc ++ tail)
  else if let .letE n t v b _ := e then
    let mut acc : Array Name := #[]
    if !(← isProp t) && (← isClass? t).isNone && isElementType t sIds then
      acc := acc.push n
    let tail ← withLetDecl n t v fun fv => countPropElemBinders sIds (b.instantiate1 fv)
    pure (acc ++ tail)
  else if e.isForall then
    forallTelescope e fun fvars body => do
      let mut acc : Array Name := #[]
      let mut sIds' := sIds
      for fv in fvars do
        let decl ← fv.fvarId!.getDecl
        let ty ← inferType fv
        if ty.consumeMData.isAppOf `BoundedSystem then
          sIds' := sIds'.push fv.fvarId!
        else if ← isProp ty then
          acc := acc ++ (← countPropElemBinders sIds' ty)
        else if (← isClass? ty).isNone && isElementType ty sIds' then
          acc := acc.push decl.userName
      let tail ← countPropElemBinders sIds' body
      pure (acc ++ tail)
  else
    pure #[]

private partial def findAlgNormViolations (sIds : Array FVarId) (e : Expr) :
    MetaM (Array String) := do
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if (fn.isConstOf ``Norm.norm || fn.isConstOf ``NNNorm.nnnorm ||
      fn.isConstOf ``Dist.dist || fn.isConstOf ``EDist.edist) &&
      args.size >= 1 && isAlgOf args[0]! sIds then
    return #[s!"forbidden norm/dist on B.Alg ({← ppExpr e})"]
  match e with
  | .forallE n ty body _ =>
    let isSys := ty.consumeMData.isAppOf `BoundedSystem
    let e1 ← findAlgNormViolations sIds ty
    let e2 ← withLocalDeclD n ty fun fv => do
      let sIds' := if isSys then sIds.push fv.fvarId! else sIds
      findAlgNormViolations sIds' (body.instantiate1 fv)
    pure (e1 ++ e2)
  | .lam n ty body _ =>
    let isSys := ty.consumeMData.isAppOf `BoundedSystem
    let e1 ← findAlgNormViolations sIds ty
    let e2 ← withLocalDeclD n ty fun fv => do
      let sIds' := if isSys then sIds.push fv.fvarId! else sIds
      findAlgNormViolations sIds' (body.instantiate1 fv)
    pure (e1 ++ e2)
  | .letE n t v b _ =>
    let e0 ← findAlgNormViolations sIds t
    let e1 ← findAlgNormViolations sIds v
    let e2 ← withLetDecl n t v fun fv => findAlgNormViolations sIds (b.instantiate1 fv)
    pure (e0 ++ e1 ++ e2)
  | .app f a =>
    let e1 ← findAlgNormViolations sIds f
    let aTy ← inferType a
    let e2 ← if !(← isProp aTy) && (← isClass? aTy).isNone then
      findAlgNormViolations sIds a else pure #[]
    pure (e1 ++ e2)
  | .proj _ _ s => findAlgNormViolations sIds s
  | _ => pure #[]

private partial def findAlgSubcontainerViolations (sIds : Array FVarId) (e : Expr) :
    MetaM (Array String) := do
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if (fn.isConstOf `Submodule || fn.isConstOf `StarSubalgebra ||
      fn.isConstOf `Subalgebra || fn.isConstOf `NonUnitalStarSubalgebra ||
      fn.isConstOf `Set || fn.isConstOf `PositiveLinearMap) &&
      args.any (fun a => isAlgOf a sIds) then
    return #[s!"forbidden subsystem container on B.Alg ({← ppExpr e})"]
  match e with
  | .forallE n ty body _ =>
    let isSys := ty.consumeMData.isAppOf `BoundedSystem
    let e1 ← findAlgSubcontainerViolations sIds ty
    let e2 ← withLocalDeclD n ty fun fv => do
      let sIds' := if isSys then sIds.push fv.fvarId! else sIds
      findAlgSubcontainerViolations sIds' (body.instantiate1 fv)
    pure (e1 ++ e2)
  | .lam n ty body _ =>
    let isSys := ty.consumeMData.isAppOf `BoundedSystem
    let e1 ← findAlgSubcontainerViolations sIds ty
    let e2 ← withLocalDeclD n ty fun fv => do
      let sIds' := if isSys then sIds.push fv.fvarId! else sIds
      findAlgSubcontainerViolations sIds' (body.instantiate1 fv)
    pure (e1 ++ e2)
  | .letE n t v b _ =>
    let e0 ← findAlgSubcontainerViolations sIds t
    let e1 ← findAlgSubcontainerViolations sIds v
    let e2 ← withLetDecl n t v fun fv => findAlgSubcontainerViolations sIds (b.instantiate1 fv)
    pure (e0 ++ e1 ++ e2)
  | .app f a =>
    let e1 ← findAlgSubcontainerViolations sIds f
    let aTy ← inferType a
    let e2 ← if !(← isProp aTy) && (← isClass? aTy).isNone then
      findAlgSubcontainerViolations sIds a else pure #[]
    pure (e1 ++ e2)
  | .proj _ _ s => findAlgSubcontainerViolations sIds s
  | _ => pure #[]

private def isIntrinsicObsType (ty : Expr) (sIds : Array FVarId) : Bool :=
  let ty := ty.consumeMData
  let args := ty.getAppArgs
  let isObsSpace (e : Expr) : Bool :=
    let e := e.consumeMData
    isAlgOf e sIds ||
      ((e.isAppOf `PositiveLinearMap.GNS || e.isAppOf `PositiveLinearMap.PreGNS) &&
        e.getAppArgs.size >= 1 && isAlgOf e.getAppArgs[0]! sIds)
  if isAlgOf ty sIds then true
  else if ty.isAppOf `ContinuousLinearMap then
    args.size >= 9 && isObsSpace args[5]! &&
      ((isObsSpace args[8]! || args[8]!.isConstOf `Complex) ||
        (args.size >= 10 && (isObsSpace args[9]! || args[9]!.isConstOf `Complex)))
  else if ty.isAppOf `LinearMap then
    args.size >= 7 && isObsSpace args[5]! &&
      (isObsSpace args[6]! || args[6]!.isConstOf `Complex)
  else if ty.isAppOf `PositiveLinearMap || ty.isAppOf `StarAlgHom then
    args.size >= 3 && isAlgOf args[1]! sIds &&
      (isAlgOf args[2]! sIds || args[2]!.isConstOf `Complex)
  else if ty.isAppOf `StarAlgEquiv then
    args.size >= 3 && isAlgOf args[1]! sIds && isAlgOf args[2]! sIds
  else if ty.isAppOf `Set then
    args.size >= 1 && isAlgOf args[0]! sIds
  else if ty.isAppOf `StarSubalgebra || ty.isAppOf `Submodule then
    args.size >= 2 && isAlgOf args[1]! sIds
  else if ty.isAppOf `StrongDual then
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
      else if mod?.any engineModules.contains then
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

/-- Recursively splits logical connectives (`∧`, `∨`, `↔`, `¬`, `→`, and `∀`) and returns
pretty-printed atomic propositions that depend on `BoundedSystem` (`sIds`) without referencing any
observable (`oIds`) or locally bound variable. -/
private partial def findSystemOnlyHypAtoms (sIds oIds : Array FVarId) (e : Expr) :
    MetaM (Array String) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
    return (← findSystemOnlyHypAtoms sIds oIds (e.getArg! 0)) ++
           (← findSystemOnlyHypAtoms sIds oIds (e.getArg! 1))
  else if e.isAppOfArity ``Not 1 then
    findSystemOnlyHypAtoms sIds oIds (e.getArg! 0)
  else if let .forallE n dom body _ := e then
    if !body.hasLooseBVars && (← isProp dom) && (← isProp body) then
      return (← findSystemOnlyHypAtoms sIds oIds dom) ++
             (← findSystemOnlyHypAtoms sIds oIds body)
    else
      -- Peel dependent `∀` quantifiers so `∀ y : B.Alg, y = x → SystemOnlyProp B` is caught.
      withLocalDeclD n dom fun fv => do
        let body' := body.instantiate1 fv
        if ← isProp body' then
          let nextOIds := if !(← isProp dom) then oIds.push fv.fvarId! else oIds
          findSystemOnlyHypAtoms sIds nextOIds body'
        else
          pure #[]
  else
    if dependsOnAny e sIds && !dependsOnAny e oIds then
      return #[s!"{← ppExpr e}"]
    else
      return #[]

/-- Builds a `Simp.Context` used for algebraic canonicalization in the numeric/multiplicity check,
by unfolding all non-witness project `def`s, collapsing `let`/`β`/`ι`/projections, and distributing
noncommutative products, scalar multiplications, stars, and linear maps over sums and
differences. -/
private def mkAuditSimpContext (env : Environment) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for (c, info) in env.constants.map₁.toList do
    if isProjectConst env c then
      let mod? := moduleOf env c
      if mod?.any witnessModules.contains || mod?.any engineModules.contains then continue
      if (← isSystemMember env c) || (← isCompilerAux env c) then continue
      if info matches .defnInfo _ then
        if !(← isProp info.type) then
          try
            thms ← thms.addDeclToUnfold c
          catch _ => pure ()
  let normRules : Array Name := #[
    ``mul_add, ``add_mul, ``sub_eq_add_neg, ``neg_add, ``neg_neg,
    ``mul_neg, ``neg_mul, ``smul_add, ``add_smul, ``smul_neg, ``neg_smul,
    ``one_mul, ``mul_one, ``zero_mul, ``mul_zero,
    ``zero_add, ``add_zero, ``one_smul, ``zero_smul, ``smul_zero,
    ``add_assoc, ``mul_assoc,
    ``star_add, ``star_sub, ``star_neg, ``star_mul, ``star_star, ``star_one, ``star_zero,
    ``map_add, ``map_sub, ``map_neg, ``map_smul, ``map_zero
  ]
  for r in normRules do
    if env.contains r then
      try
        thms ← thms.addConst r
      catch _ => pure ()
  Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true, maxSteps := 2000 })
    (simpTheorems := #[thms])

/-- Canonicalizes an algebraic expression via `Meta.simp`. Returns `none` if `simp` throws, (e.g.
`maxSteps` exceeded). -/
private def canonicalizeAlgExpr (ctx : Simp.Context) (e : Expr) : MetaM (Option Expr) := do
  try
    let (res, _) ← Meta.simp e ctx
    return some res.expr
  catch _ =>
    return none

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
  else if e.isAppOfArity ``Real.exp 1 then
    (evalPureNum? (e.getArg! 0)).map fun (_, a) => (false, s!"exp({a})")
  else if e.isAppOfArity ``Real.log 1 then
    (evalPureNum? (e.getArg! 0)).map fun (_, a) => (false, s!"log({a})")
  else if e.isAppOfArity ``Real.sqrt 1 then
    (evalPureNum? (e.getArg! 0)).map fun (_, a) => (false, s!"sqrt({a})")
  else if e.isAppOf `NormedSpace.exp && e.getAppArgs.size >= 1 then
    (evalPureNum? e.getAppArgs.back!).map fun (_, a) => (false, s!"exp({a})")
  else if e.isAppOfArity ``Nat.succ 1 then
    match evalPureNum? (e.getArg! 0) with
    | some (true, "0") => some (true, "1")
    | some (_, s) => some (false, s!"succ({s})")
    | none => none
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

private def closedZeroOne? (e : Expr) : Option Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``Zero.zero 2 then some false
  else if e.isAppOfArity ``One.one 2 then some true
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    match (e.getArg! 1).consumeMData with
    | .lit (.natVal 0) => some false
    | .lit (.natVal 1) => some true
    | _ => none
  else none

private def isObviouslyFalseHyp (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isConstOf ``False then return true
  if e.isAppOfArity ``Ne 3 then
    if ← isDefEq (e.getArg! 1) (e.getArg! 2) then return true
  if e.isAppOfArity ``Not 1 then
    let p := (e.getArg! 0).consumeMData
    if p.isAppOfArity ``Eq 3 then
      if ← isDefEq (p.getArg! 1) (p.getArg! 2) then return true
  if e.isAppOfArity ``Eq 3 then
    match closedZeroOne? (e.getArg! 1), closedZeroOne? (e.getArg! 2) with
    | some a, some b => if a != b then return true
    | _, _ => pure ()
  return false

/-- Flattens a `Meta.simp`-canonicalized additive expression into signed atomic terms
`(isPos, term)`. Returns `none` if more than 512 additive terms are generated. -/
private partial def collectSignedAddTerms (e : Expr) (sign : Bool := true) :
    Option (List (Bool × Expr)) :=
  let e := e.consumeMData
  if isZeroAtom e then
    some []
  else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Add.add 4 then
    let (a, b) := if e.isAppOfArity ``HAdd.hAdd 6 then (e.getArg! 4, e.getArg! 5)
                  else (e.getArg! 2, e.getArg! 3)
    match collectSignedAddTerms a sign, collectSignedAddTerms b sign with
    | some la, some lb =>
      let res := la ++ lb
      if res.length <= 512 then some res else none
    | _, _ => none
  else if e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Sub.sub 4 then
    let (a, b) := if e.isAppOfArity ``HSub.hSub 6 then (e.getArg! 4, e.getArg! 5)
                  else (e.getArg! 2, e.getArg! 3)
    match collectSignedAddTerms a sign, collectSignedAddTerms b (!sign) with
    | some la, some lb =>
      let res := la ++ lb
      if res.length <= 512 then some res else none
    | _, _ => none
  else if e.isAppOfArity ``Neg.neg 3 then
    collectSignedAddTerms (e.getArg! 2) (!sign)
  else
    some [(sign, e)]

/-- Tallies net integer multiplicity of each additive term and returns those with `|k| ≥ 2`. -/
private def findTermMultiplicityViolations (terms : List (Bool × Expr)) :
    List (Int × Expr) :=
  let rec tally (acc : List (Int × Expr)) : List (Bool × Expr) → List (Int × Expr)
    | [] => acc
    | (s, t) :: rest =>
      let delta : Int := if s then 1 else -1
      let rec update : List (Int × Expr) → Option (List (Int × Expr))
        | [] => none
        | (k, t') :: tl =>
          if t == t' then some ((k + delta, t') :: tl)
          else (update tl).map ((k, t') :: ·)
      match update acc with
      | some acc' => tally acc' rest
      | none => tally ((delta, t) :: acc) rest
  (tally [] terms).filter fun (k, _) => k.natAbs >= 2

/-- Ordered factors of one product (respecting non-commutative products).. -/
private partial def collectMulFactors (e : Expr) : Option (List Expr) :=
  let e := e.consumeMData
  if isOneAtom e then some []
  else if e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Mul.mul 4 then
    let (a, b) := if e.isAppOfArity ``HMul.hMul 6 then (e.getArg! 4, e.getArg! 5)
                  else (e.getArg! 2, e.getArg! 3)
    match collectMulFactors a, collectMulFactors b with
    | some la, some lb =>
      let res := la ++ lb
      if res.length <= 512 then some res else none
    | _, _ => none
  else
    some [e]

private def findFactorMultiplicityViolations (factors : List Expr) : List (Int × Expr) :=
  let rec tally (acc : List (Int × Expr)) : List Expr → List (Int × Expr)
    | [] => acc
    | t :: rest =>
      let rec update : List (Int × Expr) → Option (List (Int × Expr))
        | [] => none
        | (k, t') :: tl =>
          if t == t' then some ((k + 1, t') :: tl)
          else (update tl).map ((k, t') :: ·)
      match update acc with
      | some acc' => tally acc' rest
      | none => tally ((1, t) :: acc) rest
  (tally [] factors).filter fun (k, _) => k >= 2

/-- Flags a repeated factor inside one ordered product (`x*x`, `x*y*x`). -/
private partial def findMulFactorViolations
    (ctx : Simp.Context) (env : Environment) (e : Expr) : MetaM (Array String) := do
  let e := e.consumeMData
  let mut errs : Array String := #[]
  if isAlgOpRoot e then
    let canon? ← canonicalizeAlgExpr ctx e
    match canon? with
    | none => return errs.push "mul canonicalization failed (simp maxSteps exceeded)"
    | some e' =>
      match collectSignedAddTerms e' true with
      | none => return errs.push "mul additive term cap (512) exceeded"
      | some terms =>
        let mut seen : List Expr := []
        for (_, t) in terms do
          if !seen.any (· == t) then
            seen := t :: seen
            match collectMulFactors t with
            | none =>
              errs := errs.push "mul factor cap (512) exceeded"
            | some factors =>
              for (k, f) in findFactorMultiplicityViolations factors do
                errs := errs.push s!"mul mult {k} ({← ppExpr f})"
            match t with
            | .app fn arg =>
              errs := errs ++ (← findMulFactorViolations ctx env fn)
              let argTy ← inferType arg
              if !(← isProp argTy) && (← isClass? argTy).isNone then
                errs := errs ++ (← findMulFactorViolations ctx env arg)
            | _ =>
              if !isAlgOpRoot t then
                errs := errs ++ (← findMulFactorViolations ctx env t)
        return errs
  match e with
  | .proj _ _ s =>
    findMulFactorViolations ctx env s
  | .lam n ty body _ =>
    let a ← findMulFactorViolations ctx env ty
    let b ← withLocalDeclD n ty fun fv => findMulFactorViolations ctx env (body.instantiate1 fv)
    pure (a ++ b)
  | .forallE n ty body _ =>
    let a ← findMulFactorViolations ctx env ty
    let b ← withLocalDeclD n ty fun fv => findMulFactorViolations ctx env (body.instantiate1 fv)
    pure (a ++ b)
  | .app fn arg =>
    let mut sub ← findMulFactorViolations ctx env fn
    let argTy ← inferType arg
    if !(← isProp argTy) && (← isClass? argTy).isNone then
      sub := sub ++ (← findMulFactorViolations ctx env arg)
    pure sub
  | .letE n t v b _ =>
    let et ← findMulFactorViolations ctx env t
    let ev ← findMulFactorViolations ctx env v
    let eb ← withLetDecl n t v fun fv => findMulFactorViolations ctx env (b.instantiate1 fv)
    pure (et ++ ev ++ eb)
  | _ => pure errs

/-- Arguments that are actual data (not types, proofs, or instances). -/
private def dataArgs (e : Expr) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  for a in e.getAppArgs do
    let ty ← inferType a
    if (← isProp ty) || (← isClass? ty).isSome || ty.isSort || ty.isAppOf ``RingHom then continue
    out := out.push a.consumeMData
  return out

private partial def findRepeatedArgViolations (env : Environment) (e : Expr) :
    MetaM (Array String) := do
  let e := e.consumeMData
  let mut errs : Array String := #[]
  if let .const c _ := e.getAppFn then
    if repeatedArgHeads.contains c then
      let args ← dataArgs e
      for i in [:args.size] do
        for j in [i+1:args.size] do
          let a := args[i]!
          let b := args[j]!
          let mut same := a == b
          if !same then
            same ← withoutModifyingState <| withReducible <| isDefEq a b
          if same then
            errs := errs.push s!"self-application {c} ({← ppExpr a})"
  match e with
  | .proj _ _ s => return errs ++ (← findRepeatedArgViolations env s)
  | .lam n ty body _ =>
      let a ← findRepeatedArgViolations env ty
      let b ← withLocalDeclD n ty fun fv =>
        findRepeatedArgViolations env (body.instantiate1 fv)
      return errs ++ a ++ b
  | .forallE n ty body _ =>
      let a ← findRepeatedArgViolations env ty
      let b ← withLocalDeclD n ty fun fv =>
        findRepeatedArgViolations env (body.instantiate1 fv)
      return errs ++ a ++ b
  | .app fn arg =>
      let mut sub ← findRepeatedArgViolations env fn
      let argTy ← inferType arg
      if !(← isProp argTy) && (← isClass? argTy).isNone then
        sub := sub ++ (← findRepeatedArgViolations env arg)
      return errs ++ sub
  | .letE n t v b _ =>
      let et ← findRepeatedArgViolations env t
      let ev ← findRepeatedArgViolations env v
      let eb ← withLetDecl n t v fun fv =>
        findRepeatedArgViolations env (b.instantiate1 fv)
      return errs ++ et ++ ev ++ eb
  | _ => return errs

private partial def conclHasObs (oIds : Array FVarId) (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isAppOfArity ``Exists 2 || e.isAppOfArity ``ExistsUnique 2 then
    lambdaTelescope (e.getArg! 1) fun fvs body => do
      let mut ids := oIds
      for fv in fvs do
        if !(← isProp (← inferType fv)) then ids := ids.push fv.fvarId!
      conclHasObs ids body
  else if let .letE n t v b _ := e then
    withLetDecl n t v fun fv => do
      let ids := if !(← isProp t) then oIds.push fv.fvarId! else oIds
      conclHasObs ids (b.instantiate1 fv)
  else if e.isForall then
    forallTelescope e fun fvs body => do
      let mut ids := oIds
      for fv in fvs do
        if !(← isProp (← inferType fv)) then ids := ids.push fv.fvarId!
      conclHasObs ids body
  else if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
    return (← conclHasObs oIds (e.getArg! 0)) || (← conclHasObs oIds (e.getArg! 1))
  else
    return dependsOnAny e oIds

private partial def findDisallowedNumericConsts
    (ctx : Simp.Context) (env : Environment) (e : Expr) : MetaM (Array String) := do
  match evalPureNum? e with
  | some (true, _) => return #[]
  | some (false, desc) => return #[desc]
  | none =>
    let e := e.consumeMData
    let mut errs : Array String := #[]
    -- Check `lhs = rhs` as `lhs - rhs` so rearrangements like `x = y - x` cannot hide `2 • x`.
    if e.isAppOfArity ``Eq 3 then
      let lhs := e.getArg! 1
      let rhs := e.getArg! 2
      if isAlgOpRoot lhs || isAlgOpRoot rhs then
        match ← canonicalizeAlgExpr ctx lhs, ← canonicalizeAlgExpr ctx rhs with
        | some cl, some cr =>
          match collectSignedAddTerms cl true, collectSignedAddTerms cr false with
          | some tl, some tr =>
            for (k, t) in findTermMultiplicityViolations (tl ++ tr) do
              errs := errs.push s!"eq mult {k} ({← ppExpr t})"
          | _, _ =>
            errs := errs.push "eq additive term cap (512) exceeded"
        | _, _ =>
          errs := errs.push "eq canonicalization failed (simp maxSteps exceeded)"
    if isAlgOpRoot e then
      match ← canonicalizeAlgExpr ctx e with
      | none =>
        return errs.push "algebraic canonicalization failed (simp maxSteps exceeded)"
      | some e' =>
        match evalPureNum? e' with
        | some (true, _) => return errs
        | some (false, desc) => return errs.push desc
        | none =>
          match collectSignedAddTerms e' true with
          | none =>
            return errs.push "additive term cap (512) exceeded"
          | some terms =>
            for (k, t) in findTermMultiplicityViolations terms do
              errs := errs.push s!"mult {k} ({← ppExpr t})"
            -- Recurse into each distinct atomic term (stripping top-level alg ops already tallied)
            -- so nested expressions like `ω (x + x)` are still caught.
            let mut seen : List Expr := []
            for (_, t) in terms do
              if !seen.any (· == t) then
                seen := t :: seen
                match t with
                | .app fn arg =>
                  errs := errs ++ (← findDisallowedNumericConsts ctx env fn)
                  let argTy ← inferType arg
                  if !(← isProp argTy) && (← isClass? argTy).isNone then
                    errs := errs ++ (← findDisallowedNumericConsts ctx env arg)
                | _ =>
                  if !isAlgOpRoot t then
                    errs := errs ++ (← findDisallowedNumericConsts ctx env t)
            return errs
    match e with
    | .proj _ _ s =>
      let sub ← findDisallowedNumericConsts ctx env s
      pure (errs ++ sub)
    | .lam n ty body _ =>
      let e1 ← findDisallowedNumericConsts ctx env ty
      let e2 ← withLocalDeclD n ty fun fv =>
        findDisallowedNumericConsts ctx env (body.instantiate1 fv)
      pure (errs ++ e1 ++ e2)
    | .forallE n ty body _ =>
      let e1 ← findDisallowedNumericConsts ctx env ty
      let e2 ← withLocalDeclD n ty fun fv =>
        findDisallowedNumericConsts ctx env (body.instantiate1 fv)
      pure (errs ++ e1 ++ e2)
    | .app fn arg =>
      let mut sub ← findDisallowedNumericConsts ctx env fn
      let argTy ← inferType arg
      if !(← isProp argTy) && (← isClass? argTy).isNone then
        sub := sub ++ (← findDisallowedNumericConsts ctx env arg)
      pure (errs ++ sub)
    | .letE n t v b _ =>
      let e0 ← findDisallowedNumericConsts ctx env t
      let e1 ← findDisallowedNumericConsts ctx env v
      let e2 ← withLetDecl n t v fun fv =>
        findDisallowedNumericConsts ctx env (b.instantiate1 fv)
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

private partial def auditNestedBody
    (ctx : Simp.Context) (env : Environment) (modName declName : Name)
    (okClasses okConsts conclClasses conclConsts : NameSet)
    (systemIds otherIds : Array FVarId) (e : Expr) : MetaM (Array String) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Iff 2 || e.isAppOfArity ``Or 2 then
    let b1 ← auditNestedBody ctx env modName declName okClasses okConsts conclClasses conclConsts
      systemIds otherIds (e.getArg! 0)
    let b2 ← auditNestedBody ctx env modName declName okClasses okConsts conclClasses conclConsts
      systemIds otherIds (e.getArg! 1)
    pure (b1 ++ b2)
  else if e.isAppOfArity ``Not 1 then
    auditNestedBody ctx env modName declName okClasses okConsts conclClasses conclConsts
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
          let badNums ← findDisallowedNumericConsts ctx env ty
          unless badNums.isEmpty do
            let nums := badNums.toList.eraseDups
            errs := errs.push
              s!"({modName}) {declName} [{decl.userName}]: disallowed ∃ binder num(s) {nums}"
        oIds := oIds.push fv.fvarId!
      let tail ← auditNestedBody
        ctx env modName declName
        okClasses okConsts conclClasses conclConsts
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
      let badNums :=
        (← findDisallowedNumericConsts ctx env t) ++ (← findDisallowedNumericConsts ctx env v)
      unless badNums.isEmpty do
        lErrs := lErrs.push
          s!"({modName}) {declName} [{n}]: disallowed let num(s) {badNums.toList.eraseDups}"
    let vErrs ← findExternalLambdas systemIds v
    let vErrs := vErrs.map fun msg => s!"({modName}) {declName}: {msg}"
    let tIsObs := !(← isProp t) && isIntrinsicObsType t systemIds
    withLetDecl n t v fun fv => do
      let nextOIds := if tIsObs then otherIds.push fv.fvarId! else otherIds
      let tail ← auditNestedBody
        ctx env modName declName
        okClasses okConsts conclClasses conclConsts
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
        let badNums ← findDisallowedNumericConsts ctx env ty
        unless badNums.isEmpty do
          let nums := badNums.toList.eraseDups
          errs := errs.push
            s!"({modName}) {declName} [{decl.userName}]: disallowed numeric const(s) {nums}"
        if (← isProp ty) && !systemIds.isEmpty && bad.isEmpty then
          for rendered in ← findSystemOnlyHypAtoms systemIds oIds ty do
            errs := errs.push
              s!"({modName}) {declName} [{decl.userName}]: system-only hyp {rendered}"
      let negErrs ← match negTarget? with
        | some nt =>
          auditNestedBody ctx env modName declName okClasses okConsts conclClasses conclConsts
            systemIds oIds nt
        | none => pure #[]
      let tail ← auditNestedBody
        ctx env modName declName
        okClasses okConsts conclClasses conclConsts
        systemIds oIds body
      pure (errs ++ negErrs ++ tail)
  else
    let mut errs : Array String := #[]
    if !allowedExternalTypeTheorems.contains declName then
      let bad ← inspectConsts env conclClasses conclConsts e
      unless bad.isEmpty do
        errs := errs.push s!"({modName}) {declName}: disallowed conclusion const(s) {bad}"
      let badNums ← findDisallowedNumericConsts ctx env e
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

private def auditPropType (ctx : Simp.Context) (env : Environment) (modName declName : Name)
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
    let algNormErrs ← findAlgNormViolations #[] propTy
    for msg in algNormErrs.toList.eraseDups do
      eAcc := eAcc.push s!"({modName}) {declName}: {msg}"
    let elemBinders ← countPropElemBinders #[] propTy
    if allowedZeroElemTheorems.contains declName then
      if elemBinders.size != 0 then
        eAcc := eAcc.push
          s!"({modName}) {declName}: disallowed binder(s) on 0-element thm {elemBinders.toList}"
    else if !allowedExternalTypeTheorems.contains declName then
      if elemBinders.size != 1 then
        eAcc := eAcc.push
          s!"({modName}) {declName}: disallowed binder(s) on 1-element thm {elemBinders.toList}"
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
      let badNums ← findDisallowedNumericConsts ctx env ty
      unless badNums.isEmpty do
        let nums := badNums.toList.eraseDups
        eAcc := eAcc.push
          s!"({modName}) {declName} [{decl.userName}]: disallowed numeric const(s) {nums}"
      if (← isProp ty) then
        if !sIds.isEmpty && bad.isEmpty then
          for rendered in ← findSystemOnlyHypAtoms sIds oIds ty do
            eAcc := eAcc.push
              s!"({modName}) {declName} [{decl.userName}]: system-only hyp {rendered}"
        -- Close asymmetry with `.defnInfo`: also audit nested binders/lambdas inside top-level
        -- `Prop` hypotheses.
        eAcc := eAcc ++ (← auditNestedBody ctx env modName declName allowedHypClasses
          allowedHypConstants conclClasses conclConsts sIds oIds ty)
      if (← isObviouslyFalseHyp ty) then
        eAcc := eAcc.push
          s!"({modName}) {declName} [{decl.userName}]: contradictory hypothesis {← ppExpr ty}"
    let negErrs ← match negTarget? with
      | some nt =>
        auditNestedBody ctx env modName declName allowedHypClasses allowedHypConstants
          conclClasses conclConsts sIds oIds nt
      | none => pure #[]
    let nestErrs ← auditNestedBody ctx env modName declName allowedHypClasses allowedHypConstants
      conclClasses conclConsts sIds oIds body
    let content := negTarget?.getD body
    if content.isConstOf ``True then
      eAcc := eAcc.push s!"({modName}) {declName}: trivial `True` conclusion"
    if !oIds.isEmpty && !allowedExternalTypeTheorems.contains declName then
      unless (← conclHasObs oIds content) do
        eAcc := eAcc.push s!"({modName}) {declName}: conclusion ignores its observable args"
    pure (sIds.size, firstOk, eAcc ++ negErrs ++ nestErrs)

private partial def findDisallowedNumsInProp (ctx : Simp.Context) (env : Environment) (e : Expr) :
    MetaM (Array String) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
    return (← findDisallowedNumsInProp ctx env (e.getArg! 0)) ++
           (← findDisallowedNumsInProp ctx env (e.getArg! 1))
  else if e.isAppOfArity ``Not 1 then
    findDisallowedNumsInProp ctx env (e.getArg! 0)
  else if e.isAppOfArity ``Exists 2 then
    lambdaTelescope (e.getArg! 1) fun fvars body => do
      let mut out : Array String := #[]
      for fv in fvars do
        out := out ++ (← findDisallowedNumericConsts ctx env (← inferType fv))
      return out ++ (← findDisallowedNumsInProp ctx env body)
  else if e.isForall then
    forallTelescope e fun fvars body => do
      let mut out : Array String := #[]
      for fv in fvars do
        let ty ← inferType fv
        if ← isProp ty then
          out := out ++ (← findDisallowedNumsInProp ctx env ty)
        else
          out := out ++ (← findDisallowedNumericConsts ctx env ty)
      return out ++ (← findDisallowedNumsInProp ctx env body)
  else
    findDisallowedNumericConsts ctx env e

def auditProject : MetaM Unit := do
  let env ← getEnv
  let simpCtx ← mkAuditSimpContext env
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
    let isAutoRec :=
      (← findDeclarationRanges? declName).isNone && declName.toString.endsWith "._unsafe_rec"
    if info.isUnsafe && !isAutoRec then
      errs := errs.push s!"({modName}) {declName}: unsafe declaration"
    if Lean.isExtern env declName then
      errs := errs.push s!"({modName}) {declName}: extern declaration"
    if (Lean.Compiler.getImplementedBy? env declName).isSome then
      errs := errs.push s!"({modName}) {declName}: implemented_by declaration"
    if let .defnInfo d := info then
      if d.safety != .safe && !isAutoRec then
        errs := errs.push s!"({modName}) {declName}: non-safe definition"
    if info matches .axiomInfo _ | .opaqueInfo _ then
      errs := errs.push s!"({modName}) {declName}: axiom / opaque declaration"
      continue
    if witnessModules.contains modName then continue
    if engineModules.contains modName then
      if (← findDeclarationRanges? declName).isSome then
        if !isPrivateName declName && !allowedEngineDecls.contains declName then
          errs := errs.push
            s!"({modName}) {declName}: unlisted public declaration in engineModules"
        if info.type.getUsedConstants.contains `BoundedSystem then
          errs := errs.push
            s!"({modName}) {declName}: engineModules declaration references BoundedSystem"
        match info with
        | .thmInfo t =>
          let badNums ← findDisallowedNumsInProp simpCtx env t.type
          unless badNums.isEmpty do
            let nums := badNums.toList.eraseDups
            errs := errs.push
              s!"({modName}) {declName}: disallowed engine num(s) {nums}"
          let badMul ← findMulFactorViolations simpCtx env t.type
          unless badMul.isEmpty do
            errs := errs.push
              s!"({modName}) {declName}: disallowed engine mul {badMul.toList.eraseDups}"
          let badRep ← findRepeatedArgViolations env t.type
          unless badRep.isEmpty do
            errs := errs.push
              s!"({modName}) {declName}: disallowed engine self-apply {badRep.toList.eraseDups}"
        | _ =>
          errs := errs.push
            s!"({modName}) {declName}: non-theorem declaration in engineModules"
      continue
    if modName != `BoundedSystem.System then
      let usesCuntz :=
        exprUsesCuntzGen info.type ||
        match info with
        | .thmInfo t => exprUsesCuntzGen t.value
        | .defnInfo d => exprUsesCuntzGen d.value
        | _ => false
      if usesCuntz then
        errs := errs.push
          s!"({modName}) {declName}: references BoundedSystem.cuntz_gen outside System.lean"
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
          auditPropType simpCtx env modName declName conclClasses conclConsts d.type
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
            let elemBinders ← countPropElemBinders #[] d.type
            if elemBinders.size > 1 then
              hErrs := hErrs.push
                s!"({modName}) {declName}: disallowed binder(s) on def {elemBinders.toList}"
            for fv in fvars do
              let ty ← inferType fv
              if ← isProp ty then
                let decl ← fv.fvarId!.getDecl
                let badH ← inspectConsts env allowedHypClasses allowedHypConstants ty
                unless badH.isEmpty do
                  hErrs := hErrs.push
                    s!"({modName}) {declName} [{decl.userName}]: disallowed def hyp {badH}"
                let badNums ← findDisallowedNumericConsts simpCtx env ty
                unless badNums.isEmpty do
                  let nums := badNums.toList.eraseDups
                  let msg := s!"disallowed def hyp num(s) {nums}"
                  hErrs := hErrs.push s!"({modName}) {declName} [{decl.userName}]: {msg}"
                if !sIds.isEmpty && badH.isEmpty then
                  for rendered in ← findSystemOnlyHypAtoms sIds oIds ty do
                    hErrs := hErrs.push
                      s!"({modName}) {declName} [{decl.userName}]: system-only def hyp {rendered}"
                let nestH ← auditNestedBody simpCtx env modName declName allowedHypClasses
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
        -- Verify the body actually references at least one declared element argument
        -- (blocks dummy `(_x : B.Alg)` bypasses of the system-only hypothesis ban).
        let (usesObs, defLamErrs) ← lambdaTelescope d.value fun fvars body => do
          let mut sIds : Array FVarId := #[]
          let mut oIds : Array FVarId := #[]
          for fv in fvars do
            let ty ← inferType fv
            if ty.isAppOf `BoundedSystem then
              sIds := sIds.push fv.fvarId!
            else if !(← isProp ty) && isIntrinsicObsType ty sIds then
              oIds := oIds.push fv.fvarId!
          let lamErrs ← if sIds.isEmpty then pure #[] else findExternalLambdas sIds body
          pure (dependsOnAny body oIds, lamErrs)
        if sysCount > 0 && hasDepDataArg && !usesObs then
          errs := errs.push
            s!"({modName}) {declName}: def declares observable arg(s) but body ignores them"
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
        let algNormDefErrs :=
          (← findAlgNormViolations #[] d.type) ++ (← findAlgNormViolations #[] d.value)
        for msg in algNormDefErrs.toList.eraseDups do
          errs := errs.push s!"({modName}) {declName}: {msg}"
        let subcDefErrs :=
          (← findAlgSubcontainerViolations #[] d.type) ++
          (← findAlgSubcontainerViolations #[] d.value)
        for msg in subcDefErrs.toList.eraseDups do
          errs := errs.push s!"({modName}) {declName}: {msg}"
        if isPredDef then
          let predElemBinders ← lambdaTelescope d.value fun fvars body => do
            let mut sIds : Array FVarId := #[]
            let mut topCount : Array Name := #[]
            for fv in fvars do
              let ty ← inferType fv
              if ty.consumeMData.isAppOf `BoundedSystem then
                sIds := sIds.push fv.fvarId!
              else if isElementType ty sIds then
                topCount := topCount.push (← fv.fvarId!.getDecl).userName
            let bodyBinders ← countPropElemBinders sIds body
            pure (topCount ++ bodyBinders)
          if predElemBinders.size > 1 then
            errs := errs.push
              s!"({modName}) {declName}: disallowed binder(s) in pred body {predElemBinders.toList}"
        let badDefNums ← findDisallowedNumericConsts simpCtx env d.value
        unless badDefNums.isEmpty do
          errs := errs.push
            s!"({modName}) {declName}: disallowed def num(s) {badDefNums.toList.eraseDups}"
        for msg in defLamErrs do
          errs := errs.push s!"({modName}) {declName}: {msg}"
        if isDataDef || isPredDef || isTypeDef then
          let badMul ← findMulFactorViolations simpCtx env d.value
          unless badMul.isEmpty do
            errs := errs.push
              s!"({modName}) {declName}: disallowed def mul {badMul.toList.eraseDups}"
          let badRep ← findRepeatedArgViolations env d.value
          unless badRep.isEmpty do
            errs := errs.push
              s!"({modName}) {declName}: disallowed def self-apply {badRep.toList.eraseDups}"
        if isDataDef || isTypeDef then
          let retNums ← forallTelescope d.type fun _ ret =>
            findDisallowedNumericConsts simpCtx env ret
          unless retNums.isEmpty do
            errs := errs.push
              s!"({modName}) {declName}: disallowed def return num(s) {retNums.toList.eraseDups}"
    | .thmInfo t =>
      let thmConclClasses :=
        if allowedFiniteImpossibilityTheorems.contains declName then
          conclClasses.insert `Module.Finite
        else conclClasses
      let thmConclConsts :=
        if allowedFiniteImpossibilityTheorems.contains declName then
          conclConsts.insert `FiniteDimensional
        else conclConsts
      let (sysCount, firstIsSys, localErrs) ←
        auditPropType simpCtx env modName declName thmConclClasses thmConclConsts t.type
      if sysCount != 1 || !firstIsSys then
        errs := errs.push
          s!"({modName}) {declName}: thm must take 1 `BoundedSystem` first (found {sysCount})"
      errs := errs ++ localErrs
      let badMul ← findMulFactorViolations simpCtx env t.type
      unless badMul.isEmpty do
        errs := errs.push
          s!"({modName}) {declName}: disallowed mul {badMul.toList.eraseDups}"
      let badRep ← findRepeatedArgViolations env t.type
      unless badRep.isEmpty do
        errs := errs.push
          s!"({modName}) {declName}: disallowed self-apply {badRep.toList.eraseDups}"
      let subcThmErrs ← findAlgSubcontainerViolations #[] t.type
      for msg in subcThmErrs.toList.eraseDups do
        errs := errs.push s!"({modName}) {declName}: {msg}"
    | _ => pure ()
  unless errs.isEmpty do
    let body := String.intercalate "\n" (errs.qsort (· < ·)).toList
    throwError m!"audit FAILED ({errs.size} finding(s)):\n{body}"
  logInfo m!"audit passed: {checked} project constants, nothing flagged!"

#eval auditProject
