import ApplyGupta
import Ramsey
import Direct

/-!
# Common-toolchain target

This file requires the upstream BGT proof, the independent word-box
bridge and the whole Ramsey formalisation in ONE Lean environment.
It is intentionally excluded from the standalone conditional build.
-/
namespace Ramsey

theorem symmetric_groups :
    Precise.RandomBound ∧ Precise.NonidentityGraphBound :=
  main Gupta.linked_global_word_box

theorem alon_symmetric : SymmetricRamseyTarget :=
  Plain.plain symmetric_groups

#print axioms symmetric_groups
#print axioms alon_symmetric
#check alon_symmetric
#check symmetric_groups
#print Precise.RandomBound
#print Precise.NonidentityGraphBound
end Ramsey
