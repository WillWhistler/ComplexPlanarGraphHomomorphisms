module

public import SymPlGH.Problem.Folded.FoldedRegionCutPrepare
public import SymPlGH.Problem.PersistentFoldedSubdivisionMeasured

/-!
# Read the live and inserted coefficients of one prepared window

Every old site retains its live coefficient address. Each new cut
or midpoint has its own placed cup row in the same temporary store.
The retired names are in the original numbered site order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

end SymPlGH.Record

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH SymPlGH.Record PlaneDrawing Set Kasteleyn
open SymPlGH.Source SymPlGH.Source.MapCode
open scoped Classical

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {oldChart : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : oldChart.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)

local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "number" => M.oldBodySiteNumber site edges
local notation "oldBody" => PlaneDrawing.sweptRegionBody (M.cuts.drawing D) W

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
