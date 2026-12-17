import Ramsey
import Lean.Util.CollectAxioms

/-!
Check the transitive axiom set of every original theorem visible in the imported
project modules, including private and compiler-generated theorem declarations.
The independent Gupta project is outside this import graph.
-/
open Lean

set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut mods : NameSet := {}
  let mut used : NameSet := {}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Ramsey).isPrefixOf mod do continue
    mods := mods.insert mod
    if let .axiomInfo _ := info then throwError "Unexpected project axiom: {name}"
    unless info.isTheorem do continue
    count := count + 1
    let deps ← collectAxioms name
    for ax in deps do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom: {name} uses {ax}"
      used := used.insert ax
  if count == 0 then throwError "No project theorem declarations found"
  logInfo m!"Checked {count} theorem declarations (including generated declarations)."
  logInfo m!"Origin modules with declarations: {mods.toList}"
  logInfo m!"Axioms encountered: {used.toList}"

#print axioms Ramsey.Growth.from_small_doubling
#print axioms Ramsey.Kernels.public_errors
#print axioms Ramsey.Aggregation.adaptive_shearer
#print axioms Ramsey.Balancing.balanced_cover_of_bits
#print axioms Ramsey.Sampling.exists_sample_for_fibers
#print axioms Ramsey.Merging.band_merging
#print axioms Ramsey.Decoder.high_from_merging
#print axioms Ramsey.Decoder.low_from_sampling
#print axioms Ramsey.Assembly.Packet.count_le
#print axioms Ramsey.Reduction.Layer.containers
#print axioms Ramsey.Transfer.transfer
#print axioms Ramsey.Transfer.colouring_of_weighted_family

#print axioms Ramsey.Kernels.index_bound
#print axioms Ramsey.Model.models_eventually
#print axioms Ramsey.Local.local_count
#print axioms Ramsey.Proper.large
#print axioms Ramsey.Tree.count_sharp
#print axioms Ramsey.Fixed.joint_packets
#print axioms Ramsey.Precise.exact_ratio
#print axioms Ramsey.small_kernel_pool
#print axioms Ramsey.exponential_of_word_box
#print axioms Ramsey.main

#check Ramsey.main
#print Ramsey.Gupta.GlobalWordBox
#print Ramsey.Precise.RandomBound
#print Ramsey.Precise.NonidentityGraphBound
#print Ramsey.Precise.Monochromatic
#print Ramsey.Precise.failures
