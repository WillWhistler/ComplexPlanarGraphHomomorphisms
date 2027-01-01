module

public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionRotation

/-!
# Face steps of the fixed-palette dart expansion

A face step crosses an incidence edge and rotates at its other end.
Two face steps return to the same bipartite side. On left darts, the
tail ports follow the source vertex rotation; the interaction and head
ports alternate along the source's face cycles.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement
open scoped Classical

/-- The face permutation of the dart expansion. -/
noncomputable def dartExpansionFace (input : PlanarPottsInput) :
    Equiv.Perm (Dart (dartExpansionCode input)) :=
  facePerm (dartExpansionCode input) (dartExpansionRotation input)

end SymPlGH.Problem.Potts
