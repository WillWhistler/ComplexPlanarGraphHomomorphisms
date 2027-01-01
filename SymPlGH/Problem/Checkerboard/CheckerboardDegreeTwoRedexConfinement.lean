module

public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoDualConfinement
public import SymPlGH.Problem.Selected.SelectedRedexFaceRetention
public import SymPlGH.Problem.Selected.SelectedTrackRedex
/-!
# The complete degree-two redex is the two original cell rims

The changed carrier has no extra primal branch. The only
discarded host branches and sites follow the two actual
consecutive black contour paths.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Set

variable {source current next : MapCode} {well : source.WellFormed}
variable {valid : current.WellFormed} {nextValid : next.WellFormed}
variable {state fresh : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}
variable {nextOrigin : Fin next.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring}
variable {nextColour : (next.componentPermutationSystem nextValid).CheckerboardColouring}

private abbrev G := source.checkerboardTrackGraph well
private abbrev face := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev previous (d : Fin current.dartCount) := (face (valid := valid)).symm d

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
