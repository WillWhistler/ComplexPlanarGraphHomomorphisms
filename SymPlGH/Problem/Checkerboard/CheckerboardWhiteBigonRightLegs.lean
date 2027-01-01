module

public import SymPlGH.Problem.Checkerboard.CheckerboardBigonRimShapes
public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteBigonLostBranches
public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteCutExact
public import SymPlGH.Problem.Selected.SelectedTrackRedex
public import SymPlGH.Problem.Selected.SelectedRedexFaceRetention
public import SymPlGH.Problem.AttachedArcComplement
public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
/-!
# The retained black legs of the white-bigon replacement

The two original black spokes survive the white move. Each has
one endpoint on the retained primal rim and a free endpoint at
its old distinct black host centre.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph Set unitInterval

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev G := source.checkerboardTrackGraph well
private abbrev oldFace := source.rotationPermutation well * source.pairingPermutation well

end SymPlGH.Source.MapCode
