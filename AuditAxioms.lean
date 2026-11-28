import BoundedSystem
import Lean

open Lean

/-- Foundational axioms considered acceptable (the standard Lean universe). -/
def auditWhitelist : NameSet :=
  {``propext, ``Classical.choice, ``Quot.sound}

/-- Audit every declaration in modules prefixed `root`, reporting any non-whitelisted axiom
dependency. -/
def auditAxioms (root : Name) : CoreM Unit := do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut violations : Array (Name × List Name) := #[]
  let mods := env.header.moduleNames
  for (n, idx) in env.const2ModIdx.toList do
    if h : idx.toNat < mods.size then
      let modName := mods[idx]
      if root.isPrefixOf modName then
        checked := checked + 1
        let axioms ← Lean.collectAxioms n
        let bad := (axioms.filter fun ax => !auditWhitelist.contains ax).toList
        unless bad.isEmpty do
          violations := violations.push (n, bad)
  if violations.isEmpty then
    logInfo m!"axiom audit `{root}`: {checked} declarations checked; \
      only propext / Classical.choice / Quot.sound used"
  else
    let listing := String.intercalate "\n"
      (violations.toList.map fun (n, axs) => s!"  {n} → {axs}")
    throwError m!"axiom audit `{root}`: {violations.size}/{checked} declarations use \
      non-standard axioms:\n{listing}"

#eval auditAxioms `BoundedSystem
