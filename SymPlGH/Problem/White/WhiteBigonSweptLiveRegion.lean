module

public import SymPlGH.Problem.Checkerboard.CheckerboardBigonPrimalRim
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerFrontier
public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteBigonHostPath
public import SymPlGH.Problem.RedexDiskGluing

/-!
# The swept side at the original white face site

The original white spoke names the chosen open component.
The measured rim is made of original retained tracks, so a
wire leaving this component must meet the same live carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open SymPlGH.Bridge.RotationWheel Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

/-- Read the swept region from the original face marker, with no
choice of an unrelated side of the Jordan curve. -/
def checkerboardWhiteBigonOpenSide
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (D : PlaneDrawing (source.checkerboardTrackGraph well)) (d : Fin current.dartCount) :
    Set Plane :=
  connectedComponentIn (D.selectedImage (checkerboardLiveTrackGraph (well := well) origin colour state.2))ᶜ
    (D.point (source.checkerboardFacePoint well (origin d)))

end SymPlGH.Source.MapCode
