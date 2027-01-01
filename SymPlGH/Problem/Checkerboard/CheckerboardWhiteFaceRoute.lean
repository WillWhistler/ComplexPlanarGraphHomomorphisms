module

public import SymPlGH.Problem.Checkerboard.CheckerboardHostIncidence
public import SymPlGH.Problem.Selected.SelectedTrackRedex

/-!
# The original dual route inside an old white face

The old dual forest connects the original terminals of a white
face. That face has no live host. The route, and the two former
white spokes up to their active midpoints, use the old complement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom.MultiGraph Set unitInterval

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (D : PlaneDrawing (source.checkerboardTrackGraph well))

private abbrev oldFace := source.rotationPermutation well * source.pairingPermutation well
private abbrev live := checkerboardLiveTrackGraph (well := well) origin colour state.2
private abbrev forest := source.checkerboardDualEdges state.2

end SymPlGH.Source.MapCode
