module

public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumJoin
public import SymPlGH.Problem.Planar.PlanarPottsFacePortJoin

/-!
# First bridge at named face ports

Both selected physical darts are face ports. Their predecessor
corners determine the cross-component vertex join. The exact
colouring law compares the named ports and has multiplicity one.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open scoped Classical

/-- Place two separate connected plane maps together at named face
ports, using their predecessor corners for the actual vertex join. -/
noncomputable def joinDisjointPlanarPottsInputAtFacePorts
    (left right : PlanarPottsInput)
    (leftPort : Fin left.val.dartCount)
    (rightPort : Fin right.val.dartCount) : PlanarPottsInput :=
  joinDisjointPlanarPottsInput left right
    (predecessorCorner left leftPort)
    (predecessorCorner right rightPort)

end SymPlGH.Problem
