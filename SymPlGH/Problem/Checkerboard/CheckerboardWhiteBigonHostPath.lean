module

public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteFaceCutArc
public import SymPlGH.Source.NamedSteinerForest
public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves
/-!
# The same white crosscut becomes part of the next live host

The two retired chart edges become dual bridges between the two
old black faces and the old white interior. The next host needs
both bridges and all the old dual path between their inner ends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom.MultiGraph Set

variable {source current next : MapCode} {well : source.WellFormed}
variable {valid : current.WellFormed} {nextValid : next.WellFormed}
variable {state nextState : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}
variable {nextOrigin : Fin next.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (nextRead : source.CheckerboardForestRead well nextState next nextValid nextOrigin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (nextColour : (next.componentPermutationSystem nextValid).CheckerboardColouring)

private abbrev f := source.rotationPermutation well * source.pairingPermutation well
private abbrev q := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev newFace := next.rotationPermutation nextValid * next.pairingPermutation nextValid
private abbrev name (d : Fin current.dartCount) := source.checkerboardEdgeName well (origin d)

end SymPlGH.Source.MapCode
