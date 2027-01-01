module

public import SymPlGH.Problem.Rational.RationalRimBodyAssembly
public import SymPlGH.Problem.Rational.RationalRimBodyGrafts
public import SymPlGH.Problem.Numbered.NumberedSweptRootStates

/-!
# Assemble the rational cap with its generated graft histories

Each open component is rooted at its first written rim lead. Each
closed component is rooted at its own printed key. Their native
states retain the traces computed from these same root addresses.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set Kasteleyn PlaneDrawing BodyContour PlanarityLRRealization PlaneOrientation
open CategoryTheory MonoidalCategory ExactPairing SymPlGH SymPlGH.Source SymPlGH.PhysicalPassage
open SymPlGH.Bridge.RotationWheel
open scoped Classical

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
local notation "closed" => closedComponentLabels component R.word active
local notation "key" => M.measuredBodyComponentNumber site edges
local notation "rimKind" => fun p : (cutDrawing).SweptCutPort W => kind (Subtype.val p)
local notation "rimPass" => fun p : (cutDrawing).SweptCutPort W => pass (Subtype.val p)

attribute [local irreducible] rationalRimBodyGraftsProgram rationalRimBodyTreeProgram
  numberedBodyTreeProgram rationalRimBodyIncidenceProgram

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
