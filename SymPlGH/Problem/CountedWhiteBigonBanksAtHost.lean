module

public import SymPlGH.Problem.CountedWhiteBigonGateSnapshot
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.White.WhiteBigonRetainedHostGerms
public import SymPlGH.Problem.CountedWhiteBigonBankLayout
public import SymPlGH.Problem.Swept.SweptEmittedContacts
/-!
# Print both banks at the original white-bigon host attachments

Clean original segment meetings keep both physical gate midpoints
clear. The same old host-row endpoints then fix the two numerical
cuts of the common measured bank.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CountedWhiteBigonGateSnapshot

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval PlaneOrientation
open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode
open PlaneDrawing.SweptSharedComponentRim

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  {C : FieldedCheckerboardCutRead source well step}
  {drawn : PlaneDrawing (source.checkerboardTrackGraph well)} {clock : ℕ}
  (snapshot : CountedWhiteBigonGateSnapshot C drawn clock)
  {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} [Finite V] [Fintype E] {chart : Plane ≃ₜ Plane}
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {rim : SweptSegmentChart chart snapshot.gate.physicalRimTrace}

variable (M : old.SweptWindowSubdivision rim snapshot.gate.chart)

local notation "cutDrawing" => M.cuts.drawing D
local notation "aug" => PlaneDrawing.sweptWindowAugmentedDrawing cutDrawing snapshot.gate.chart
  (SweptSegmentChart.SweptWindowSubdivision.clear M) (SweptSegmentChart.SweptWindowSubdivision.rimRow M)
local notation "Port" => PlaneDrawing.SweptCutPort cutDrawing snapshot.gate.chart
local notation "Site" => PlaneDrawing.SweptWindowRimSite cutDrawing snapshot.gate.chart
local notation "slot" => originalRimPortAt (clear := M.clear) (row := M.rimRow)

end SymPlGH.Record.CountedWhiteBigonGateSnapshot
