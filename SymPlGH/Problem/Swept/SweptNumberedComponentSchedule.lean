module

public import SymPlGH.Problem.Numbered.NumberedComponentBlockSchedule
public import SymPlGH.Problem.Swept.SweptNumberedCutPorts
public import SymPlGH.Problem.Swept.SweptSharedComponentRim

/-!
# The ordered component edits at the measured original cut

The first column is the original directed flag or the flag emitted
at its actual rim contact. The second column names that flag's
connected component of the selected old body.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH PlaneDrawing Set Kasteleyn
open SymPlGH.Source SymPlGH.Source.MapCode
open scoped BigOperators

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E)

local notation "cutDrawing" => M.cuts.drawing D
local notation "labels" => PlaneDrawing.SweptRegionLabel cutDrawing W
local notation "component" => PlaneDrawing.sweptCutComponent cutDrawing W

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
