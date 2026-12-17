import IndependentBridge
import Ramsey.GuptaBridge

/-!
# Linking the pinned Gupta proof to the Ramsey structure input

Integration target for a common Lean and Mathlib toolchain. Build
IndependentBridge.lean in the Gupta environment and port the Ramsey import
graph to the same versions first. This file is deliberately separate from
the Lean 4.34 default target. Compiling the two projects individually does
not certify this linkage.
-/
namespace Ramsey.Gupta

theorem linked_global_word_box : GlobalWordBox :=
  @IndependentAudit.global_word_box_quasipoly

theorem linked_gupta_input : Ramsey.Scales.GuptaInput :=
  gupta_input linked_global_word_box

#print axioms linked_global_word_box
#print axioms linked_gupta_input

end Ramsey.Gupta
