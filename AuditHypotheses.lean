import BoundedSystem
import Lean

open Lean Meta

/-- Constants that should never appear in a hypothesis of a core-theory theorem:
either already proved unconditionally for every `BoundedSystem` (e.g. `IsNilpotent`)
or external graph/finiteness scaffolding outside Axioms 1–5. -/
def forbiddenHypConstants : NameSet :=
  {``IsNilpotent, ``FiniteDimensional, ``Fintype, ``Finite}

/-- Explicit core-theory regime-split theorems whose global side-condition on `B` is
intentional (not a missing axiom). Simple `B.fwd = 0`, `B.fwd ≠ 0`, `B.fwd ^ 2 = 0`,
and `B.fwd ^ 2 ≠ 0` regime hypotheses are also automatically recognized. -/
def allowedRegimeTheorems : NameSet :=
  {`BoundedSystem.fwd_sq_eq_zero_or_norm_fwd_sq_eq_of_commute_proj,
   `BoundedSystem.not_commute_proj_of_norm_fwd_sq_lt}

/-- Check whether an expression is one of the standard depth-1 / depth-2 regime predicates
(`B.fwd = 0`, `B.fwd ≠ 0`, `B.fwd ^ 2 = 0`, `B.fwd ^ 2 ≠ 0`) by checking that it mentions
`BoundedSystem.fwd` and no forbidden or existential quantifiers. -/
private def isSimpleFwdRegime (e : Expr) : Bool :=
  let consts := e.getUsedConstants
  let hasFwd := consts.any (· == `BoundedSystem.fwd)
  let hasEq := consts.any (fun c => c == ``Eq || c == ``Ne)
  let hasForbidden := consts.any (fun c =>
    c == ``Exists || c == ``IsNilpotent || c == ``FiniteDimensional ||
    c == ``Fintype || c == ``Finite)
  hasFwd && hasEq && !hasForbidden

/-- Audit public core-theory theorems for forbidden/redundant constants in hypothesis positions
(hard error), and global `Prop` side-conditions depending solely on `B : BoundedSystem` (warning),
which often signal an unencoded axiom consequence. Uses `forallTelescope` (without unfolding `Not`
or `Iff`) and ignores the final binder when the conclusion is `False`, so proof-by-contradiction
theorems are not flagged. -/
def auditHypotheses (root : Name) : MetaM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut checked : Nat := 0
  let mut forbiddenHits : Array (Name × List Name) := #[]
  let mut systemSideHyps : Array (Name × String) := #[]
  for (n, idx) in env.const2ModIdx.toList do
    if h : idx.toNat < mods.size then
      let modName := mods[idx]
      if root.isPrefixOf modName && !isPrivateName n then
        if let some (.thmInfo info) := env.find? n then
          checked := checked + 1
          let (localBad, localSide) ← forallTelescope info.type fun fvars body => do
            let hypCount :=
              if body.isConstOf ``False && fvars.size > 0 then fvars.size - 1
              else fvars.size
            let mut sysFVars : Array FVarId := #[]
            let mut otherFVars : Array FVarId := #[]
            for i in [:hypCount] do
              let fv := fvars[i]!
              let ty ← inferType fv
              if ty.isAppOf `BoundedSystem then
                sysFVars := sysFVars.push fv.fvarId!
              else if !(← isProp ty) then
                otherFVars := otherFVars.push fv.fvarId!
            let mut badAcc : Array (Name × List Name) := #[]
            let mut sideAcc : Array (Name × String) := #[]
            for i in [:hypCount] do
              let fv := fvars[i]!
              let ty ← inferType fv
              let bad :=
                (ty.getUsedConstants.filter forbiddenHypConstants.contains).toList.eraseDups
              unless bad.isEmpty do
                badAcc := badAcc.push (n, bad)
              if (← isProp ty) && !sysFVars.isEmpty && !allowedRegimeTheorems.contains n then
                let usesSys := sysFVars.any (fun id => ty.containsFVar id)
                let usesOther := otherFVars.any (fun id => ty.containsFVar id)
                if usesSys && !usesOther && !isSimpleFwdRegime ty then
                  let ppTy ← ppExpr ty
                  sideAcc := sideAcc.push (n, s!"{ppTy}")
            pure (badAcc, sideAcc)
          forbiddenHits := forbiddenHits ++ localBad
          systemSideHyps := systemSideHyps ++ localSide
  unless forbiddenHits.isEmpty do
    let listing := String.intercalate "\n"
      (forbiddenHits.toList.map fun (n, cs) => s!"  {n} → forbidden hyp constants {cs}")
    throwError m!"hypothesis audit `{root}`: {forbiddenHits.size} forbidden \
      hypotheses:\n{listing}"
  if systemSideHyps.isEmpty then
    logInfo m!"hypothesis audit `{root}`: {checked} theorems checked; \
      0 suspicious system-only side-conditions"
  else
    let listing := String.intercalate "\n"
      (systemSideHyps.toList.map fun (n, ty) => s!"  {n} : ({ty})")
    logWarning m!"hypothesis audit `{root}`: {systemSideHyps.size} unrecognized \
      system-only side-condition(s) (verify regime split vs. missing axiom):\n{listing}"

#eval auditHypotheses `BoundedSystem
