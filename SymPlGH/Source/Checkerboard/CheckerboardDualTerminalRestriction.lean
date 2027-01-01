module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveContourPorts

/-!
# Restrict black host terminals within an unchanged dual forest

Any new terminal still names a black host side already present in
the old carrier. The old subtree between any two such terminals
is sufficient for their new host tree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev f := source.rotationPermutation well * source.pairingPermutation well
private abbrev q := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev src := source.checkerboardEdgeSource (f (well := well))
private abbrev dst := source.checkerboardEdgeTarget (f (well := well))
private abbrev old := source.checkerboardDualEdges state.2

end SymPlGH.Source.MapCode
