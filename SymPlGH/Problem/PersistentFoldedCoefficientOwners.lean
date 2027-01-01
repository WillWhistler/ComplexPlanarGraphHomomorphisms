module

public import SymPlGH.Problem.PersistentFoldedSubdivisionMeasured
public import SymPlGH.Problem.Checkerboard.CheckerboardOpenFoldRationalBody
public import SymPlGH.Problem.Folded.FoldedIndexedCoefficientOwners

/-!
# Read the current coefficient handles on the numbered folded grafts

The root and children are those printed by the measured cut.
Their site numbers name the current index, whose entries name the
immutable archive. New auxiliary leaves join that same read.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH SymPlGH.Record Kasteleyn Set PlaneDrawing PlanarityLRRealization
open SymPlGH.Source SymPlGH.Source.MapCode

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {oldChart : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : oldChart.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E) (gateNumber : B ↪ ℕ)

local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "address" => M.oldBodySiteAddress site edges

variable [DecidableEq (M.cuts.Piece × Bool)]
  {X : ((V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece) → Set Plane} {Y : (M.cuts.Piece × Bool) → Set Plane}
  {plates : ∀ v, ExactDrawingVertexDisk (M.cuts.drawing D).subdivide v (X v)}
  {bands : ∀ e, ExactDrawingEdgeStrip plates e (Y e)}
  {rotation : RotationRows (M.cuts.graph G).subdivide}
  {tree : SelectedSubgraph (M.cuts.graph G).subdivide}
  {word final : List (Dart (M.cuts.Piece × Bool))}

attribute [local irreducible] persistentFoldedSubdivisionCoefficientIndexProgram foldedIndexedCoefficientOwnersProgram
  rationalRimBodyIncidenceProgram rationalRimBodyGraftsProgram

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
