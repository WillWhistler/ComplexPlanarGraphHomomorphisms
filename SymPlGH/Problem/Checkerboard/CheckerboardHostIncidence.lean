module

public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import PlanarHom.PlanarityLRRealizationGermPieces
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents

/-!
# A dual route meets only its own live host

A path in the recorded dual forest intersects the full live
carrier only in the host tree of its own active face. The
proof compares the literal original tracks and their endpoints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom PlanarHom.MultiGraph Set unitInterval

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev oldFace := source.rotationPermutation well * source.pairingPermutation well
private abbrev newFace := current.rotationPermutation valid * current.pairingPermutation valid
abbrev deletedEdges := source.checkerboardDualEdges state.2
private abbrev G := source.checkerboardTrackGraph well
private abbrev live := checkerboardLiveTrackGraph (well := well) origin colour state.2
private abbrev host (f : OrbitQuotient (newFace (valid := valid))) :=
  checkerboardLiveFaceTree (well := well) origin colour state.2 f

variable (forestApart : Disjoint (source.checkerboardPrimalEdges state.2) (deletedEdges (source := source) (state := state)))
variable (liveApart : Disjoint (checkerboardActiveOriginalEdges well origin)
  (source.checkerboardPrimalEdges state.2 ∪ deletedEdges (source := source) (state := state)))

end SymPlGH.Source.MapCode
