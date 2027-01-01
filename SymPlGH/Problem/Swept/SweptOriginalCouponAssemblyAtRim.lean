module

public import SymPlGH.Problem.Swept.SweptForwardCouponAssemblyAtRim
public import SymPlGH.Problem.CutSubdivisionCouponTable

/-!
# Assemble the numbered cap states from the original coupon table

The emitted cut retains the original carrier types and passage data.
The paid component assembly reads the same old coupon at each retained
site and uses the original cup at each inserted cut or midpoint.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH PlaneDrawing Set Kasteleyn BodyContour PlanarityLRRealization
open CategoryTheory MonoidalCategory ExactPairing
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.PhysicalPassage SymPlGH.Algorithm.Pfaffian
open SymPlGH.Bridge.RotationWheel
open scoped Classical

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B] [DecidableEq E]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) {code : MapCode} {well : code.WellFormed}
  (align : EdgeOccurrenceAlignment code well G) (edges : Fin (Fintype.card E) ≃ E)
  [Finite V] [DecidableEq M.cuts.Piece] [DecidableEq ((M.cuts.drawing D).SweptCutPort W)]
  [DecidableEq ((M.cuts.drawing D).SweptRegionLabel W)]
  (R : (M.cuts.drawing D).SweptSharedComponentRim W M.clear M.rimRow)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart E → C} {pass : ∀ d, Passages host (kind d)}
  (duality : ∀ e s, ExactPairing (kind (e,s)) (kind (e,!s)))

local notation "cutDrawing" => M.cuts.drawing D
local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W
local notation "oldGraph" => OrderedEdgeCuts.graph (SweptWindowSubdivision.cuts M) G
local notation "Cut" => PlaneDrawing.SweptCutPort cutDrawing W
local notation "augmented" => PlaneDrawing.sweptWindowAugmentedDrawing cutDrawing W
  (SweptWindowSubdivision.clear M) (SweptWindowSubdivision.rimRow M)
local notation "edgeNumber" => M.capEdgeNumber align edges
local notation "portNumber" => M.capPortNumber align edges
local notation "component" => PlaneDrawing.sweptCutComponent cutDrawing W
local notation "cutPass" => fun d => pass (M.cuts.subdividedOriginalDart d)
local notation "rimKind" => fun p : (cutDrawing).SweptCutPort W => kind (M.cuts.subdividedOriginalDart (Subtype.val p))
local notation "rimPass" => fun p : (cutDrawing).SweptCutPort W => pass (M.cuts.subdividedOriginalDart (Subtype.val p))
local notation "pairings" => M.cuts.ribbonPairingsSubdivided duality
local notation "piece" => SweptRimNumberedState (host := host) (pass := cutPass) R pairings edgeNumber portNumber
local notation "active" => PlaneDrawing.sweptActiveComponents cutDrawing W
local notation "closed" => closedComponentLabels component R.word active
local notation "key" => M.measuredBodyComponentNumber site edges

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
