module

public import SymPlGH.Problem.Numbered.NumberedOriginalSharedRimRoster
public import SymPlGH.Problem.Swept.SweptMeasuredBodyIncidenceRows
public import SymPlGH.Problem.Swept.SweptDistinctRimSites
public import SymPlGH.Problem.White.WhiteBigonMeasuredCapRegion

/-!
# Compile the old body schedule from the original rim slots

Each occupied slot carries the real directed cut flag and its
numbered interior tail. The printed rim traversal feeds the same
marked old half-edge incidence machine.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom.Complexity PairProjectionMachines

private abbrev N := BitEncoding.nat
private abbrev Mark := (N.prod N).list
private abbrev Rim := (N.prod BitEncoding.bool).prod Mark.list

end SymPlGH

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH PlaneDrawing Set unitInterval Kasteleyn
open SymPlGH.Source SymPlGH.Source.MapCode
open PlaneDrawing.SweptSharedComponentRim

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E) {n : ℕ} (site : V ≃ Fin n)

local notation "cutDrawing" => M.cuts.drawing D
local notation "cutGraph" => M.cuts.graph G
local notation "aug" => sweptWindowAugmentedDrawing cutDrawing W M.clear M.rimRow
local notation "Port" => PlaneDrawing.SweptCutPort cutDrawing W
local notation "index" => originalRimIndex (clear := M.clear) (row := M.rimRow)
local notation "component" => PlaneDrawing.sweptCutComponent cutDrawing W

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

namespace SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim

open SymPlGH PlanarHom MultiGraph PlaneDrawing Kasteleyn Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
  {colour : (current.componentPermutationSystem valid).CheckerboardColouring}
  {drawn : PlaneDrawing (source.checkerboardTrackGraph well)} {d : Fin current.dartCount}
  (J : NumberedWhiteBigonGateRim colour well state origin drawn d)

variable {X E : Type} [Finite X] [Fintype E] {G : MultiGraph X E}
  {D : PlaneDrawing G} {chart : Plane ≃ₜ Plane}
  (old : SweptSegmentChart chart (fun e : E => range (D.curve e)))
  (rim : SweptSegmentChart chart J.physicalRimTrace)

end SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim
