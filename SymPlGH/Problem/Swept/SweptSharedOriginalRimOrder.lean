module

public import SymPlGH.Problem.RadialVertexStar
public import SymPlGH.Problem.Marked.MarkedRayCyclicOrder
public import SymPlGH.Problem.OrientedRibbonCharts
public import SymPlGH.Problem.Measured.MeasuredOriginalAngularOrder
public import SymPlGH.Problem.Swept.SweptSharedRimCollarArms
public import SymPlGH.Problem.AnnularWordLanes
public import SymPlGH.Problem.AttachedArcComplement
public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.Selected.SelectedTrackRedex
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
/-!
# Read the whole shared body on the printed original rim

The exact short original arms compare the shared trimmed order
to the original numerical rim. Recut at the first surviving
contact, keeping the forward or reflected direction explicit.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open Set unitInterval Kasteleyn CirclePoleChart RadialPottsAssemblyGeometry PlaneOrientation

variable {V E : Type} [Finite E] {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (R : D.SweptSharedComponentRim W clear row)

local notation "aug" => sweptWindowAugmentedDrawing D W clear row
local notation "rim" => SelectedSubgraph.edges (sweptWindowRim D W clear row)
local notation "body" => sweptTrimmedDrawing W rim R.plates
local notation "Port" => D.SweptCutPort W

/-- The actual original numbered site of a directed rim end. -/
def originalRimIndex (p : Port) : Fin (Nat.card (D.SweptWindowRimSite W)) :=
  row.label.symm (outerSite (clear := clear) p)

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
