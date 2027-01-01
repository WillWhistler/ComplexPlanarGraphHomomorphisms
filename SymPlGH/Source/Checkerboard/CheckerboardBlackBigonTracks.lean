module

public import SymPlGH.Source.Checkerboard.CheckerboardBlackBigonPaths

/-!
# A black bigon introduces no new geometric track occurrence

The primal forest is unchanged and its terminals only shrink.
Surviving black terminals cannot use either new dual link, so
that merge introduces no newly used host track.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation Set

variable {source current next : MapCode} {well : source.WellFormed}
variable {valid : current.WellFormed} {nextValid : next.WellFormed}
variable {state nextState : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}
variable {nextOrigin : Fin next.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (nextRead : source.CheckerboardForestRead well nextState next nextValid nextOrigin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (nextColour : (next.componentPermutationSystem nextValid).CheckerboardColouring)

private abbrev P := source.checkerboardPrimalEdges state.2
private abbrev Q := source.checkerboardDualEdges state.2
private abbrev p := source.rotationPermutation well
private abbrev f := p (well := well) * source.pairingPermutation well
private abbrev cur := current.rotationPermutation valid
private abbrev name (d : Fin current.dartCount) := source.checkerboardEdgeName well (origin d)

end SymPlGH.Source.MapCode
