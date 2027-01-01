module

public import SymPlGH.Problem.Numbered.NumberedClosedBodyComponents
public import SymPlGH.Problem.Swept.SweptComponentIncidenceKeys
public import SymPlGH.Problem.Swept.SweptNaturalComponentRim

/-!
# Read the closed scalar components of the actual selected old body

The interior site row includes the original isolated sites.
A component contributes one scalar exactly when none of its
original directed rim flags is exposed.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH PlaneDrawing Set Kasteleyn BodyContour
open PlanarHom.Complexity SymPlGH.Source SymPlGH.Source.MapCode

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)

local notation "cutDrawing" => M.cuts.drawing D
local notation "cutGraph" => M.cuts.graph G
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W
local notation "component" => PlaneDrawing.sweptCutComponent cutDrawing W
local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece

variable {n : ℕ} (site : ((V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece) ≃ Fin n)

variable [Finite V] [DecidableEq ((M.cuts.drawing D).SweptRegionLabel W)]
  (edges : List (M.cuts.Piece × Bool))
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edgeOrder : Fin (Fintype.card E) ≃ E)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
