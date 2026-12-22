/- Modified 2026-12-22 from uniform/Compare.lean in famininoo/singmaster-lean
d645e6b0d695ce6121d4e5594a84c00d60c6ecdd, Apache License 2.0. -/
import Lean

/- Standalone comparison; no imports from the proof project or from the target.
It checks the compiled expression, not the pretty-printed statement.
The target and proof are loaded separately and without running extensions. -/
open Lean

private def kind (c : ConstantInfo) : Nat :=
  match c with
  | .defnInfo _ => 0
  | .inductInfo _ => 1
  | .ctorInfo _ => 2
  | .recInfo _ => 3
  | .opaqueInfo _ => 4
  | .thmInfo _ => 5
  | .axiomInfo _ => 6
  | .quotInfo _ => 7

private def compareResult (goal proof : Environment) (target theoremName : Name) : IO Unit := do
  let some (.defnInfo defn) := goal.toKernelEnv.find? target
    | throw (IO.userError s!"missing target {target}")
  let some (.thmInfo thm) := proof.toKernelEnv.find? theoremName
    | throw (IO.userError s!"missing theorem {theoremName}")
  unless thm.levelParams.isEmpty && thm.type == defn.value do
    throw (IO.userError s!"theorem does not match target {target}")
  IO.println s!"OK: {theoremName} type matches separately elaborated {target}."
  let mut frontier := defn.value.getUsedConstants ++ #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  for _ in [:(goal.constants.map₁.size + 2)] do
    if frontier.isEmpty then break
    let mut next := #[]
    for n in frontier do
      if seen.contains n then continue
      seen := seen.insert n
      let some a := goal.toKernelEnv.find? n | throw (IO.userError s!"unknown in target: {n}")
      let some b := proof.toKernelEnv.find? n | throw (IO.userError s!"unknown in proof: {n}")
      unless kind a == kind b && a.levelParams == b.levelParams && a.type == b.type &&
        a.value? true == b.value? true do
        throw (IO.userError s!"declaration differs for {n}")
      for d in a.getUsedConstantsAsSet do
        if !seen.contains d then next := next.push d
    frontier := next
  unless frontier.isEmpty do throw (IO.userError "traversal incomplete")
  IO.println s!"OK: compared types, universes, available bodies and declaration kinds for {seen.toList.length} constants reachable from the target and three standard axioms."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let goal ← importModules #[{module := `Targets}] {} (trustLevel := 0) (loadExts := false)
  let proof ← importModules #[{module := `BlockATG.All}] {} (trustLevel := 0) (loadExts := false)
  compareResult goal proof `Main686 `BlockATG.not_erdos_686
  compareResult goal proof `Square686 `BlockATG.not_erdos_686_square
  compareResult goal proof `Progression686 `BlockATG.forbidden_progression
  compareResult goal proof `ManyFactors `BlockATG.many_prime_factors
  compareResult goal proof `DivisorBound `BlockATG.common_divisor
