module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveContour
public import SymPlGH.Source.Checkerboard.CheckerboardTrackSteiner

/-!
# Exact retained terminal sets in the unchanged primal forest

Every next flag has a literal original predecessor. Within an
old vertex tree, the names retained after an unchanged primal
update are precisely the forest edges required by its surviving
original terminal sites.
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

private abbrev p := source.rotationPermutation well
private abbrev q := current.rotationPermutation valid
private abbrev h := next.rotationPermutation nextValid
private abbrev src := source.checkerboardEdgeSource (p (well := well))
private abbrev dst := source.checkerboardEdgeTarget (p (well := well))

variable (read : source.CheckerboardForestRead well state current valid origin)
variable (nextRead : source.CheckerboardForestRead well nextState next nextValid nextOrigin)

end SymPlGH.Source.MapCode
