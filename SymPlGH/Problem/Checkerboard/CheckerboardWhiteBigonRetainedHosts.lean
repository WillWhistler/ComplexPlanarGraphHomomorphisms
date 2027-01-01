module

public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteBigonHostPath
public import SymPlGH.Source.Checkerboard.CheckerboardRetainedBlackTrees
public import SymPlGH.Source.Checkerboard.CheckerboardLiveContour

/-!
# Old black host support remains after a white bigon

The retired black spokes are the two outer gate halves of the
new host. Their old face centres still serve the old terminal
paths. All other black terminal flags retain their addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph Set

variable {source current next : MapCode} {well : source.WellFormed}
variable {valid : current.WellFormed} {nextValid : next.WellFormed}
variable {state nextState : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}
variable {nextOrigin : Fin next.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (nextRead : source.CheckerboardForestRead well nextState next nextValid nextOrigin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (nextColour : (next.componentPermutationSystem nextValid).CheckerboardColouring)

private abbrev name (a : Fin current.dartCount) := source.checkerboardEdgeName well (origin a)
private abbrev f := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev g := next.rotationPermutation nextValid * next.pairingPermutation nextValid

end SymPlGH.Source.MapCode
