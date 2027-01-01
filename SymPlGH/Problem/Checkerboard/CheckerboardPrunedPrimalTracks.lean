module

public import SymPlGH.Source.Checkerboard.CheckerboardUnchangedPrimalPruning
public import SymPlGH.Source.NamedSteinerForest
public import SymPlGH.Problem.Selected.SelectedTrackRedex

/-!
# Every lost original vertex branch reaches a retired chart

The unchanged primal forest describes which old named edges
are pruned. Their two actual half-edge occurrences and their
old terminal sites lie in the literal closed support difference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom PlanarHom.MultiGraph Set

variable {source current next : MapCode} {well : source.WellFormed}
variable {valid : current.WellFormed} {nextValid : next.WellFormed}
variable {state nextState : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}
variable {nextOrigin : Fin next.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (nextRead : source.CheckerboardForestRead well nextState next nextValid nextOrigin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (nextColour : (next.componentPermutationSystem nextValid).CheckerboardColouring)

private abbrev G := source.checkerboardTrackGraph well
private abbrev p := source.rotationPermutation well
private abbrev q := current.rotationPermutation valid
private abbrev src := source.checkerboardEdgeSource (p (well := well))
private abbrev dst := source.checkerboardEdgeTarget (p (well := well))
private abbrev oldForest := source.checkerboardPrimalEdges state.2
private abbrev before := checkerboardLiveTrackGraph (well := well) origin colour state.2
private abbrev after := checkerboardLiveTrackGraph (well := well) nextOrigin nextColour nextState.2

end SymPlGH.Source.MapCode
