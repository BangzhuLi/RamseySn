import Target
import Plain

theorem Ramsey.direct (gupta : Ramsey.Gupta.GlobalWordBox) : SymmetricRamseyTarget :=
  Ramsey.Plain.plain (Ramsey.main gupta)

#check Ramsey.direct
#print SymmetricRamseyTarget
#print axioms Ramsey.direct
