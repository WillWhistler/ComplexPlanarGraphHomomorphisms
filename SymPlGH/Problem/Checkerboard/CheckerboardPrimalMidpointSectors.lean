module

public import SymPlGH.Problem.Checkerboard.CheckerboardMidpointOrder
public import SymPlGH.Problem.Measured.MeasuredCornerGap
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import PlanarHom.PlaneDiskSquareMap
public import PlanarHom.PlanarNeighborhoods
public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import PlanarHom.PlanarityLRRealizationGermPieces
public import Mathlib.Topology.Order.DenselyOrdered
/-!
# The two actual face spokes on opposite sides of a primal rim

Starting with a reversed incoming primal arm, the original flag
names the dual spoke on the vacant side. Its mate names the other
spoke. Both tests use the same orientation as the other sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData (HostDart)
open SymPlGH.Bridge.RotationWheel

variable {source : MapCode} {well : source.WellFormed}
variable (D : MeasuredPlaneDrawing (source.checkerboardTrackRows well))

private abbrev primal := checkerboardTrackPrimalDart (code := source)
private abbrev dual := checkerboardTrackDualDart (code := source)
private abbrev chart := source.checkerboardMidpoint well
private abbrev rows := source.checkerboardTrackRows well
private abbrev G := source.checkerboardTrackGraph well

end SymPlGH.Source.MapCode
