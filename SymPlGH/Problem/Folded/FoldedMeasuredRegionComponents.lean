module

public import SymPlGH.Problem.Folded.FoldedRegionComponentRoots

/-!
# Read the complete measured component census of a folded region

The inward rows retain the original half-edge anchor needed for
each rooted graft. The same site column continues to control the
ordered insertions and the closed scalar factors.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH SymPlGH.Record PlaneDrawing Set Kasteleyn BodyContour
open SymPlGH.Source SymPlGH.Source.MapCode

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  [Finite V] [DecidableEq ((M.cuts.drawing D).SweptRegionLabel W)]

local notation "CutDrawing" => M.cuts.drawing D
local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "Number" => M.oldBodySiteNumber site edges
local notation "Cut" => PlaneDrawing.SweptCutPort CutDrawing W
local notation "component" => PlaneDrawing.sweptCutComponent CutDrawing W
local notation "OldBody" => PlaneDrawing.sweptRegionBody CutDrawing W
local notation "key" => M.measuredBodyComponentNumber site edges

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
