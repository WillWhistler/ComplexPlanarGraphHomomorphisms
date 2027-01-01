module

public import SymPlGH.Source.Checkerboard.CheckerboardPrimalJoinTracks
public import SymPlGH.Source.Checkerboard.CheckerboardBigonDeletion

/-!
# A black bigon's dual joins cannot reach a surviving black terminal

Both flags of the black bigon retire. The opposite endpoint of
its two new dual links comes from a white face. A path from any
surviving black terminal therefore cannot need either new link.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev face := source.rotationPermutation well * source.pairingPermutation well
private abbrev src := source.checkerboardEdgeSource (face (well := well))
private abbrev dst := source.checkerboardEdgeTarget (face (well := well))
private abbrev name (d : Fin current.dartCount) := source.checkerboardEdgeName well (origin d)

end SymPlGH.Source.MapCode
