module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveContourPorts
public import SymPlGH.Source.Checkerboard.CheckerboardDualOccurrenceForest
public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation
public import SymPlGH.Problem.Measured.MeasuredRedexPorts

/-!
# The connected original host tree and its exact live cut ports

The host collar uses the occurrence subdivision of the same
named dual forest as the current black face. Its departing
live ports are exactly the old black spokes of that face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
  (read : source.CheckerboardForestRead well state current valid origin)
  (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev f := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev g := source.rotationPermutation well * source.pairingPermutation well
private abbrev G := source.checkerboardTrackGraph well

private abbrev host (fibre : OrbitQuotient (f (valid := valid))) :=
  checkerboardLiveFaceTree (well := well) origin colour state.2 fibre

end SymPlGH.Source.MapCode
