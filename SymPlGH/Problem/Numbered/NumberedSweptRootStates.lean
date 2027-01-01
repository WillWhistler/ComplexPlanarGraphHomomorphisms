module

public import SymPlGH.Problem.Numbered.NumberedSweptRootedBody
public import SymPlGH.Problem.Swept.SweptSignedOpenCap
public import SymPlGH.Problem.Numbered.NumberedClosedBodyCapPlacement

/-!
# Evaluate capped components at their original printed roots

The open root is the inward endpoint of the first cut port. A
closed root uses the first dart in its actual rotation if it has
one. The same tree and forest writer serves either choice.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlanarityLRRealization.RotationRows

open MultiGraph MultiGraph.Kasteleyn

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E] (rotation : RotationRows G)

/-- Use the head of the numbered rotation, retaining its original
typed incidence. -/
def bodyStartPort (v : V) : Option {a : Dart E // (G.dartPair a).1 = v} :=
  (rotation.row v).head?.attachWith _ (fun d h => (rotation.mem v d).mp (List.mem_of_head? h))

/-- The body start port is the head of the rotation row. -/
@[simp] theorem bodyStartPort_map_val (v : V) :
    (rotation.bodyStartPort v).map Subtype.val = (rotation.row v).head? :=
  Option.attachWith_map_subtype_val _ _

end PlanarHom.PlanarityLRRealization.RotationRows

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set Kasteleyn PlaneDrawing BodyContour PlanarityLRRealization PlaneOrientation
open CategoryTheory MonoidalCategory ExactPairing SymPlGH SymPlGH.Source SymPlGH.PhysicalPassage

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B] [Finite V]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)
  [DecidableEq M.cuts.Piece] [DecidableEq ((M.cuts.drawing D).SweptCutPort W)]
  [DecidableEq ((M.cuts.drawing D).SweptRegionLabel W)]
  (R : (M.cuts.drawing D).SweptSharedComponentRim W M.clear M.rimRow)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (M.cuts.Piece × Bool) → C} {pass : ∀ d, Passages host (kind d)}
  (pairings : ∀ e : M.cuts.Piece × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))
  {rotation : RotationRows (M.cuts.graph G).subdivide} (table : NumberedRibbonCouponTable rotation kind pass)
  {code : MapCode} {well : code.WellFormed} (align : MapCode.EdgeOccurrenceAlignment code well G)

local notation "cutDrawing" => M.cuts.drawing D
local notation "oldGraph" => OrderedEdgeCuts.graph (SweptWindowSubdivision.cuts M) G
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W
local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "Cut" => PlaneDrawing.SweptCutPort cutDrawing W
local notation "component" => PlaneDrawing.sweptCutComponent cutDrawing W
local notation "oldSiteNumber" => M.oldBodySiteNumber site edges
local notation "number" => M.originalHalfEdgeNumber edges
local notation "edgeNumber" => M.capEdgeNumber align edges
local notation "portNumber" => M.capPortNumber align edges
local notation "augmented" => PlaneDrawing.sweptWindowAugmentedDrawing cutDrawing W
  (SweptWindowSubdivision.clear M) (SweptWindowSubdivision.rimRow M)
local notation "piece" => SweptRimNumberedState (host := host) (pass := pass) R pairings edgeNumber portNumber
local notation "active" => PlaneDrawing.sweptActiveComponents cutDrawing W
local notation "closedLabels" => closedComponentLabels component R.word active

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
