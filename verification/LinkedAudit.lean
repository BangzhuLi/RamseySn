import Linked
import Lean.Util.CollectAxioms

/-! Check a closed proof of the Mathlib-only target and its actual dependencies. -/
open Lean

example : SymmetricRamseyTarget := Ramsey.alon_symmetric
example : Ramsey.Precise.RandomBound ∧ Ramsey.Precise.NonidentityGraphBound :=
  Ramsey.symmetric_groups

#check Ramsey.alon_symmetric
#print SymmetricRamseyTarget
#print axioms Ramsey.alon_symmetric
#print axioms Ramsey.symmetric_groups
#print axioms IndependentAudit.global_word_box_quasipoly
#print axioms BGT.theorem11Quasipoly

set_option maxHeartbeats 16000000 in
run_cmd do
  for goal in [`Ramsey.alon_symmetric, `Ramsey.symmetric_groups,
               `IndependentAudit.global_word_box_quasipoly, `BGT.theorem11Quasipoly] do
    let some info := (← getEnv).find? goal | throwError "Missing theorem {goal}"
    unless info.isTheorem do throwError "Expected theorem {goal}"
    let axioms ← collectAxioms goal
    for ax in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency in {goal} on {ax}"
    logInfo m!"Checked {goal} with dependencies {axioms.toList}"
