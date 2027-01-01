module

public import SymPlGH.Problem.GeneratedSweptCouponBody
public import SymPlGH.Problem.Swept.SweptNumberedBodyTree

/-!
# The original incidence and root rows generate the placed body

At a boundary component the printed first lead determines the
root cut. With no boundary the printed root site and one original
port suffice, including the empty rotation of an isolated site.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set unitInterval Kasteleyn PlaneDrawing BodyContour PlanarityLRRealization PlaneOrientation
open CategoryTheory MonoidalCategory ExactPairing SymPlGH SymPlGH.Source SymPlGH.PhysicalPassage

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B] [Finite V]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)
  [DecidableEq M.cuts.Piece] [DecidableEq ((M.cuts.drawing D).SweptCutPort W)]
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (M.cuts.Piece × Bool) → C} {pass : ∀ d, Passages host (kind d)}
  (pairings : ∀ e : M.cuts.Piece × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))
  {rotation : RotationRows (M.cuts.graph G).subdivide} (table : NumberedRibbonCouponTable rotation kind pass)

local notation "cutDrawing" => M.cuts.drawing D
local notation "oldGraph" => OrderedEdgeCuts.graph (SweptWindowSubdivision.cuts M) G
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W
local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "Edge" => M.cuts.Piece × Bool
local notation "oldSiteNumber" => M.oldBodySiteNumber site edges
local notation "edgeNumber" => M.originalHalfEdgeNumber edges

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
