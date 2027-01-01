module

public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoRimSeam
public import SymPlGH.Problem.Selected.SelectedRedexFaceRetention
public import SymPlGH.Problem.Selected.SelectedTrackRedex
public import SymPlGH.Problem.Measured.MeasuredRedexPorts

/-!
# The exact two single-rail ports of the degree-two redex

The outer primal arm at the last chart and the other arm at
the retained first chart belong to the common carrier. Both
are outside the selected two-cell redex and depart at its
literal original midpoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn Set unitInterval

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring}

private abbrev f := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev previous (d : Fin current.dartCount) := (f (valid := valid)).symm d
private abbrev mid (d : Fin current.dartCount) := source.checkerboardMidpoint well (origin d)

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
