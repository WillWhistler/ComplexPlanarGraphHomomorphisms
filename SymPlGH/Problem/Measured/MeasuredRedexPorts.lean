module

public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import SymPlGH.Problem.Measured.MeasuredCornerGap
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import PlanarHom.PlaneDiskSquareMap
public import PlanarHom.PlanarNeighborhoods
public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import PlanarHom.PlanarityLRRealizationGermPieces
public import Mathlib.Topology.Order.DenselyOrdered
public import SymPlGH.Problem.Selected.SelectedTrackRedex

/-!
# Literal common tracks leaving a selected redex

A small circle at an original redex site meets every departing
common occurrence exactly at the point on its measured ray.
The occurrence and its orientation specify the port.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Kasteleyn PlanarityLRRealization RadialPottsAssemblyGeometry CirclePoleChart
open SymPlGH.Bridge.RotationWheel Set unitInterval

variable {V E : Type} {G : MultiGraph V E}

/-- The original incidence occurrences through which shared
tracks depart from a selected redex. -/
def SelectedSubgraph.departingCommonDarts (redex common : SelectedSubgraph G) : Set (Dart E) :=
  {a | (G.dartPair a).1 ∈ redex.vertices ∧ a.1 ∈ common.edges ∧ a.1 ∉ redex.edges}

namespace PlaneDrawing

variable (D : PlaneDrawing G)

end PlaneDrawing

variable [DecidableEq (Dart E)] {R : RotationRows G} (D : MeasuredPlaneDrawing R)

end PlanarHom.MultiGraph
