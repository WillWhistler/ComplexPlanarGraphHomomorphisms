module

public import SymPlGH.Problem.Folded.FoldedMeasuredRegionComponents
public import SymPlGH.Problem.Folded.FoldedRegionComponentReferences
public import SymPlGH.Problem.Folded.FoldedMeasuredOwnerRetirement

/-!
# Read each measured component through the original graft trace

The same earlier-coefficient lookup used for one rooted body resolves
the entire roster. A component leaf uses each of its original sites
once, before the measured residual closures and nested insertion.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH SymPlGH.Record Kasteleyn Set PlaneDrawing PlanarityLRRealization

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {oldChart : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : oldChart.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)

local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "address" => M.oldBodySiteAddress site edges

variable [DecidableEq M.cuts.Piece] [DecidableEq ((M.cuts.drawing D).SweptCutPort W)]
  {rotation : RotationRows (M.cuts.graph G).subdivide} {word : List (Dart (M.cuts.Piece × Bool))}

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
