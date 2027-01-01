module

public import SymPlGH.Problem.Numbered.NumberedBodyTreeRecovery
public import SymPlGH.Problem.RimBodyScheduleProgram

/-!
# Choose the swept spanning tree from its exact numbered old row

The selected parent records retain the original half-edge census
position and its direction. An isolated original root needs no
parent record.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Relation

open Set Kasteleyn PlaneDrawing SymPlGH SymPlGH.Source
open scoped Classical

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)

local notation "cutDrawing" => M.cuts.drawing D
local notation "oldGraph" => OrderedEdgeCuts.graph (SweptWindowSubdivision.cuts M) G
local notation "body" => PlaneDrawing.sweptRegionBody cutDrawing W
local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "originalRow" => M.originalHalfEdgeRow edges
/-- The site numbers of the actual marked original incidence row. -/
def bodyTreeSiteName : (Site) ↪ ℕ :=
  (M.oldBodySiteNumber site edges).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

local notation "name" => M.bodyTreeSiteName site edges

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
