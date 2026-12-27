module

public import Ramsey.GuptaBridge
public import Ramsey.Tight
public import Ramsey.Model
public import Ramsey.Precise

@[expose] public section

/-!
# The main reduction

The sole external argument is the full global word-box statement
of the companion Gupta bridge. There is no graph counting hypothesis,
kernel enumeration hypothesis, packet or asymptotic assumption.
-/

namespace Ramsey

theorem small_kernel_pool : Tight.Pool := Model.models_eventually

theorem exponential_of_word_box (gupta : Gupta.GlobalWordBox) : Scales.ExponentialTail :=
  Scales.exponential Scales.local_estimate Scales.global_estimate
    (Tight.supply (Gupta.gupta_input gupta) small_kernel_pool)

/-- Both conclusions use only nonidentity elements, with one fair coin
per inversion orbit in the random model. -/
theorem main (gupta : Gupta.GlobalWordBox) :
    Precise.RandomBound ∧ Precise.NonidentityGraphBound :=
  Precise.faithful (exponential_of_word_box gupta)

end Ramsey
