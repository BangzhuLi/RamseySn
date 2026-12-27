module

public import Ramsey.ScalesTransfer
public import Ramsey.CompletePackets

@[expose] public section

/-!
The complete local decoding, the quantitative counting transfer, and
all growth estimates, with two named structural inputs.
-/
namespace Ramsey
open Transfer Scales
theorem from_structure_and_enumeration (models : NeumannInput) (structureTheorem : GuptaInput) :
    HighProbability ∧ GraphBound :=
  Scales.main models structureTheorem Fixed.joint_packets
end Ramsey
