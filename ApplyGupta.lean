module

public import IndependentBridge
public import Ramsey.GuptaBridge

@[expose] public section

/-! Link the word-box hypothesis in the reduction to the pinned EffectiveBGT proof. -/
namespace Ramsey.Gupta

theorem linked_global_word_box : GlobalWordBox :=
  @IndependentAudit.global_word_box_quasipoly

theorem linked_gupta_input : Ramsey.Scales.GuptaInput :=
  gupta_input linked_global_word_box


end Ramsey.Gupta
