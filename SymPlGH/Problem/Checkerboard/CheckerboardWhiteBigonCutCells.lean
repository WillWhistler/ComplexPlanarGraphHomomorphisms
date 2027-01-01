module

public import SymPlGH.Problem.Checkerboard.CheckerboardBigonPrimalRim
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerFrontier
public import SymPlGH.Problem.JordanCrosscutCells
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.CycleFromTwoPaths
/-!
# The two regions cut out of the old white bigon

The crosscut runs from the two named old chart midpoints
through the old white dual tree. Each new cell has one of the
original primal rim paths and the same crosscut as its boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph Set unitInterval
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationWheel

variable {source current : MapCode} {well : source.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

private abbrev live (valid : current.WellFormed)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring) :=
  checkerboardLiveTrackGraph (well := well) origin colour state.2

end SymPlGH.Source.MapCode
