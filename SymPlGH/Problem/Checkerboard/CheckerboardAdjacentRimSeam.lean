module

public import SymPlGH.Problem.Checkerboard.CheckerboardCappedPathSites

/-!
# The exact shared boundary of consecutive black corner rims

When the three active chart midpoints are distinct, the two
primal paths meet only at the shared midpoint. The same holds
for each mixed pair. The whole rims therefore share just the
common original host arc.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring}

private abbrev q := current.rotationPermutation valid
private abbrev f := @q current valid * current.pairingPermutation valid
private abbrev previous (d : Fin current.dartCount) := (f (valid := valid)).symm d
private abbrev mid (d : Fin current.dartCount) := source.checkerboardMidpoint well (origin d)

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
