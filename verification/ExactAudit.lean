import Linked
import Lean.Util.CollectAxioms

/-! Extra mechanical audit: syntactic constant type (not just unification);
audit the linked conclusions and the real upstream theorem. -/
open Lean

#check Ramsey.alon_symmetric
#check Ramsey.symmetric_groups
#check Ramsey.Gupta.linked_global_word_box
#check BGT.theorem11Quasipoly
#print axioms Ramsey.Plain.colourEquiv
#print axioms Ramsey.Plain.badFunctions_card
#print axioms Ramsey.Plain.allFunctions_card
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let some thm := env.find? `Ramsey.alon_symmetric | throwError "missing conclusion"
  unless thm.isTheorem && thm.type == mkConst `SymmetricRamseyTarget do
    throwError "Theorem's type is not exactly the target constant"
  logInfo "Exact syntactic theorem type: SymmetricRamseyTarget (no binders)."
  let some targ := env.find? `SymmetricRamseyTarget | throwError "missing target"
  logInfo m!"Target type: {targ.type}"
  for name in [`Ramsey.alon_symmetric, `Ramsey.symmetric_groups,
      `Ramsey.Gupta.linked_global_word_box, `Ramsey.Gupta.linked_gupta_input,
      `IndependentAudit.global_word_box_quasipoly, `BGT.theorem11Quasipoly,
      `Ramsey.Plain.colourEquiv, `Ramsey.Plain.badFunctions_card,
      `Ramsey.Plain.allFunctions_card] do
    let some _ := env.find? name | throwError "missing {name}"
    let deps ← collectAxioms name
    for dep in deps do
      unless [`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "{name}: unexpected dependency {dep}"
    logInfo m!"{name}: {deps.toList}"
