module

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
public import SymPlGH.Problem.NamedSweptGateExit
public import SymPlGH.Problem.DisjointBoundaryLegs
public import PlanarHom.PlaneDrawingMap
public import Mathlib.Analysis.Normed.Module.Convex
public import SymPlGH.Problem.ClosedDiskFamilies
public import SymPlGH.Problem.Swept.SweptWindowContactPreparation
public import SymPlGH.Problem.White.WhiteBigonNumberedGateCorridors

/-!
# Read redirected leads from the actual numbered white window

The attached drawing starts from the swept subdivision of the
original old bank. Its new leads use those exact cut ports and
one original directed gate of the printed white face.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn SymPlGH

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (H : Plane ≃ₜ Plane)
  (clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk H))

/-- The old physical vertex of a named cut port. -/
def sweptWindowCutSite (p : D.SweptCutPort H) : D.SweptWindowVertex H :=
  ⟨sweptOldEnd G p.val.1.1 p.val.1.2,
    (homeomorphicClosedDisk_isCompact H).isClosed.closure_subset (SweptCutPort.read D H clear p).2.2.1⟩

end PlanarHom.MultiGraph.PlaneDrawing

namespace SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim

open Set unitInterval PlanarHom MultiGraph PlaneDrawing Kasteleyn SymPlGH
open SymPlGH.Source

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
  {colour : (current.componentPermutationSystem valid).CheckerboardColouring}
  {drawn : PlaneDrawing (source.checkerboardTrackGraph well)} {d : Fin current.dartCount}
  {J : NumberedWhiteBigonGateRim colour well state origin drawn d}
  {X E B : Type} [Fintype E] [Fintype B]
  {G : MultiGraph X E} {D : PlaneDrawing G} {chart : Plane ≃ₜ Plane} {boundary : B → Set Plane}
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {rim : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision rim J.chart)

local notation "cutDrawing" => OrderedEdgeCuts.drawing (SweptSegmentChart.SweptWindowSubdivision.cuts M) D
local notation "CutPort" => PlaneDrawing.SweptCutPort cutDrawing J.chart
local notation "body" => PlaneDrawing.sweptWindowDrawing cutDrawing J.chart M.clear
local notation "cutSite" => PlaneDrawing.sweptWindowCutSite cutDrawing J.chart M.clear

end SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim
