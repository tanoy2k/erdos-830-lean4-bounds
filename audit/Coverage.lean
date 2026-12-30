/- Environment-level coverage: enumerates every constant compiled in the `Amicable` modules,
lists the public theorems, and checks axioms of each constant against the standard whitelist. -/
import Amicable
import Lean.Util.CollectAxioms
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut consts : Nat := 0
  let mut mods : Nat := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Amicable).isPrefixOf mod do continue
    mods := mods + 1
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing constant {n}"
      consts := consts + 1
      if ci matches ConstantInfo.axiomInfo _ then throwError "custom axiom {n}"
      let ax ← collectAxioms n
      unless ax.all (fun a => ok.contains a) do throwError "nonstandard axioms in {n}: {ax}"
      if (ci matches ConstantInfo.thmInfo _) && !n.isInternalDetail then
        logInfo m!"THEOREM {n}"
  logInfo m!"MODULES {mods} CONSTANTS_CHECKED {consts}"
