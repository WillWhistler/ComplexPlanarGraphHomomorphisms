module

public import SymPlGH.Problem.Folded.FoldedMeasuredOwnerNames
public import SymPlGH.Problem.PersistentFoldedCoefficientOwners

/-!
# Retire the original sites of a measured rooted fold

The ordered body read names the original root and graft children.
Added cut and midpoint sites can supply coefficients but have no
stable original owner address.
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
local notation "Old" => MultiGraph.subdivide (M.cuts.graph G)
local notation "address" => M.oldBodySiteAddress site edges
local notation "singleton" => SelectedSubgraph.singletonOwner (G := Old)

variable [DecidableEq (M.cuts.Piece × Bool)]
  {U : ((V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece) → Set Plane} {S : (M.cuts.Piece × Bool) → Set Plane}
  {plates : ∀ v, ExactDrawingVertexDisk (M.cuts.drawing D).subdivide v (U v)}
  {bands : ∀ e, ExactDrawingEdgeStrip plates e (S e)}
  {rotation : RotationRows (M.cuts.graph G).subdivide}
  {tree : SelectedSubgraph (M.cuts.graph G).subdivide}
  {word final : List (Dart (M.cuts.Piece × Bool))}

attribute [local irreducible] rationalRimBodyIncidenceProgram rationalRimBodyGraftsProgram
  numberedBodyGraftSitesProgram foldedRetiredOwnerNamesProgram measuredOwnerSitesProgram
  markedBodyGraftsProgram markedOwnerSitesProgram

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
