module

public import SymPlGH.Problem.CountedWhiteBigonBanksAtHost
public import SymPlGH.Problem.White.WhiteBigonNumberedRimBanks

/-!
# Read the selected gate split as typed original banks

The counted gate already prints both ordered bank lists at the
old host midpoints. Their distinct measured addresses identify
both lists with the typed split of the same rim word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CountedWhiteBigonGateSnapshot

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval PlaneOrientation
open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open PlaneDrawing.SweptSharedComponentRim

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  {C : FieldedCheckerboardCutRead source well step}
  {drawn : PlaneDrawing (source.checkerboardTrackGraph well)} {clock : ℕ}
  (snapshot : CountedWhiteBigonGateSnapshot C drawn clock)
  {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} [Finite V] [Fintype E] {chart : Plane ≃ₜ Plane}
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {rim : SweptSegmentChart chart snapshot.gate.physicalRimTrace}
  (M : old.SweptWindowSubdivision rim snapshot.gate.chart)

local notation "Draw" => OrderedEdgeCuts.drawing (SweptSegmentChart.SweptWindowSubdivision.cuts M) D
local notation "H" => snapshot.gate.chart
local notation "aug" => PlaneDrawing.sweptWindowAugmentedDrawing Draw H M.clear M.rimRow
local notation "Port" => PlaneDrawing.SweptCutPort Draw H
local notation "Site" => PlaneDrawing.SweptWindowRimSite Draw H
local notation "slot" => originalRimPortAt (clear := M.clear) (row := M.rimRow)

end SymPlGH.Record.CountedWhiteBigonGateSnapshot
