module

public import SymPlGH.Problem.RadialVertexStar
public import SymPlGH.Problem.Marked.MarkedRayCyclicOrder
public import SymPlGH.Problem.OrientedRibbonCharts
public import SymPlGH.Problem.BasedBodyOrientation
public import Mathlib.Data.List.NodupEquivFin
public import SymPlGH.Problem.Body.BodyExteriorPaths
public import SymPlGH.Problem.RoundRimRows
public import SymPlGH.Problem.RoundRimRecut
public import Mathlib.Data.Finset.Max
public import SymPlGH.Problem.Swept.SweptChordPhysicalGate
public import SymPlGH.Problem.RoundDiskChord
public import PlanarHom.CirclePoleChart
public import SymPlGH.Problem.Swept.SweptGateExteriorCorridor
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.Swept.SweptCrossingRoster
public import SymPlGH.Problem.RoundRimTraversal
public import SymPlGH.Problem.RoundLegCrossing
public import SymPlGH.Problem.Swept.SweptProperArcPhysicalGate
public import SymPlGH.Problem.ProperDiskArcIsotopy
public import SymPlGH.Problem.ProperArcFamilyIsotopy
public import SymPlGH.Problem.RelativeEvacuationLegs
public import SymPlGH.Problem.Measured.MeasuredEndSeamComplement
public import PlanarHom.RadialPottsAssemblyRibbonMiddle
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.RoundRimArcCoordinates
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport
public import Mathlib.Data.List.FinRange
public import SymPlGH.Problem.Swept.SweptRegionCapPlacement
public import SymPlGH.Problem.White.WhiteBigonAttachedCutLeads

/-!
# Read the capped component on the original swept rim

The genuine exterior cap word retains the same old half-edges.
Starting at its first lead, the original numbered rim visits the
component's surviving marks in that cap order or its reverse.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement

open Set unitInterval Kasteleyn BodyContour RibbonDrawing CirclePoleChart RadialPottsAssemblyGeometry PlaneOrientation

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  {root : V ⊕ E} (P : D.SweptRegionCapPlacement W root)
  (clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W))

local notation "Port" => D.SweptCutPort W
local notation "cutSite" => D.sweptWindowCutSite W clear
local notation "outgoing" => D.sweptCutOutgoing W

private abbrev outerPoint (p : Port) := D.point (cutSite p).val

end PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement
