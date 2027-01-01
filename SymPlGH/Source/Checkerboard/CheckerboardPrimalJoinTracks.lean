module

public import SymPlGH.Source.Checkerboard.CheckerboardPrimalTerminalJoins
public import SymPlGH.Source.Checkerboard.CheckerboardDualTerminalRestriction

/-!
# A primal join introduces no new geometric track occurrence

Both contracted edges already have their full primal tracks in
the old chart carrier. Every terminal surviving the join has its
old address and old colour, so each unchanged dual component
needs only its old host tree.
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
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (nextColour : (next.componentPermutationSystem nextValid).CheckerboardColouring)

private abbrev before := checkerboardLiveTrackGraph (well := well) origin colour state.2
private abbrev after := checkerboardLiveTrackGraph (well := well) nextOrigin nextColour nextState.2
private abbrev name (d : Fin current.dartCount) := source.checkerboardEdgeName well (origin d)
private abbrev p := source.rotationPermutation well
private abbrev f := p (well := well) * source.pairingPermutation well

end SymPlGH.Source.MapCode
