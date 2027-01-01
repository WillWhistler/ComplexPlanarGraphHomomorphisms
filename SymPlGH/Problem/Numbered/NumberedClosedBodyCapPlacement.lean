module

public import SymPlGH.Problem.RimBodyClosedComponentProgram
public import SymPlGH.Problem.Swept.SweptAssembledNativeCaps
public import SymPlGH.Problem.Swept.SweptNaturalComponentRim
/-!
# Place the caps of the printed closed components

The closed key is the address of a live interior root. Its cap
is formed in the same measured subdivision, with the same
numbered residual pairs and no surviving exterior socket.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement

open Set unitInterval Kasteleyn BodyContour

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [Finite V] [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  [DecidableEq (D.SweptRegionLabel W)]
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} {root : V ⊕ E}
  (P : D.SweptRegionCapPlacement W root) (R : D.SweptSharedComponentRim W clear row)

end PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH PlaneDrawing Set Kasteleyn BodyContour
open SymPlGH.Source SymPlGH.Source.MapCode

section ComponentRoots

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : ((V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece) ≃ Fin n)
  [Finite V] [DecidableEq ((M.cuts.drawing D).SweptRegionLabel W)]

local notation "cutDrawing" => M.cuts.drawing D
local notation "cutGraph" => M.cuts.graph G
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W

end ComponentRoots

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) {code : MapCode} {well : code.WellFormed}
  (align : EdgeOccurrenceAlignment code well G) (edges : Fin (Fintype.card E) ≃ E)
  [Finite V] [DecidableEq ((M.cuts.drawing D).SweptRegionLabel W)]

local notation "cutDrawing" => M.cuts.drawing D
local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W
local notation "edgeNumber" => M.capEdgeNumber align edges
local notation "portNumber" => M.capPortNumber align edges

variable (R : (M.cuts.drawing D).SweptSharedComponentRim W M.clear M.rimRow)
  (input : RimBodyInput) (flags : Fin (n+Nat.card M.cuts.Cut+Nat.card M.cuts.Piece) → Bool)
  (incidenceRead : rimBodyIncidenceProgram.run input = M.measuredOldBodyIncidence site edges)
  (siteRead : rimBodySiteSidesProgram.run input = List.ofFn flags)
  (exactSite : ∀ v : (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece,
    flags (M.oldBodySiteNumber site edges v) = true ↔ v ∈ ((M.cuts.drawing D).sweptRegionBody W).vertices)
  (a : ℕ)

include incidenceRead siteRead exactSite

variable [DecidableEq M.cuts.Piece] [DecidableEq ((M.cuts.drawing D).SweptCutPort W)]

open CategoryTheory MonoidalCategory ExactPairing SymPlGH.PhysicalPassage

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (M.cuts.Piece × Bool) → C} {pass : ∀ d, Passages host (kind d)}
  (pairings : ∀ e : M.cuts.Piece × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))

local notation "rimKind" => fun p : (cutDrawing).SweptCutPort W => kind (Subtype.val p)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
