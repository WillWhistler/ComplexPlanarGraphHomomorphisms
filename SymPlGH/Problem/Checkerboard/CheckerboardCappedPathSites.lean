module

public import SymPlGH.Problem.Checkerboard.CheckerboardAdjacentHostArc

/-!
# The literal sites of a capped corner path

Outside its own retained tree, each path visits just its two
original active midpoints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring} {d : Fin current.dartCount}
variable (routes : CheckerboardLiveCornerRoutes well valid origin colour state.2 d)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))

private abbrev f := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev previous (d : Fin current.dartCount) := (f (valid := valid)).symm d
private abbrev mid (d : Fin current.dartCount) := source.checkerboardMidpoint well (origin d)

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
