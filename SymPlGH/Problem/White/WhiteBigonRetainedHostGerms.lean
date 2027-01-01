module

public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteBigonRightLegs
public import SymPlGH.Problem.White.WhiteBigonNumberedGateCorridors
public import SymPlGH.Problem.Checkerboard.CheckerboardBlackCornerBoundary
public import SymPlGH.Problem.White.WhiteBigonNumberedGateRim
public import SymPlGH.Source.Checkerboard.CheckerboardBigonDeletion
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoRootContour
public import SymPlGH.Source.Map.MapForwardOrbitTour
public import SymPlGH.Problem.Measured.MeasuredRedexPorts
public import SymPlGH.Problem.PlaneOccurrenceArc

/-!
# The two outgoing hosts at a numbered white bigon

The original printed gates and both retained host legs share
their literal original chart midpoints. The measured host
germs leave the selected redex along those exact occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Set unitInterval PlanarHom.MultiGraph Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationWheel

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
  (read : source.CheckerboardForestRead well state current valid origin)
  (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev G := source.checkerboardTrackGraph well

end SymPlGH.Source.MapCode
