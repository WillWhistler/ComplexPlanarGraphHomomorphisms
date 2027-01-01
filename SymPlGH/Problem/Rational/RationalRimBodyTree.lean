module

public import SymPlGH.Problem.Rational.RationalRimBodySiteSides
public import SymPlGH.Problem.Swept.SweptNumberedBodyTree

/-!
# Tree rows from the exact rational rim reader

The tree scanner consumes the same marked incidence as the component
schedule. Its directions are positions in the original half-edge row.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured PlanarHom.Complexity

abbrev N_rationalRimBodyTree := natBitEncoding
abbrev Q_rationalRimBodyTree := ratBitEncoding
abbrev RationalRimBodyTree.Sites := listBitEncoding (prodBitEncoding boolBitEncoding (prodBitEncoding Q_rationalRimBodyTree Q_rationalRimBodyTree))
open RationalRimBodyTree
abbrev RationalRimBodyTree.Ends := listBitEncoding (prodBitEncoding N_rationalRimBodyTree N_rationalRimBodyTree)
abbrev RationalRimBodyTree.Rim := listBitEncoding rationalNamedSweepSegmentEncoding

/-- Read the tree at the printed original site in the rational window. -/
noncomputable def rationalRimBodyTreeProgram :
    Program (RationalRimBodyInput × ℕ) (List BodyTreeRecord)
      (prodBitEncoding rationalRimBodyInputEncoding N_rationalRimBodyTree) (listBitEncoding bodyTreeRecordBits) := by
  let framed := projectFirst rationalRimBodyInputEncoding N_rationalRimBodyTree
  let root := projectSecond rationalRimBodyInputEncoding N_rationalRimBodyTree
  let ends := (projectSecond Sites Ends).comp (projectSecond Rim (prodBitEncoding Sites Ends))
  let read := bodyHalfEdgeMarksProgram.comp (rationalRimBodySiteSidesProgram.fanout ends)
  exact numberedBodyTreeProgram.comp ((read.comp framed).fanout root)

end SymPlGH

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set Kasteleyn PlaneDrawing SymPlGH SymPlGH.Source

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n m : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)
  (q : gates.RationalRows) (gatesName : B ↪ ℕ) (order : Fin m ≃ gates.Address)

local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "cutDrawing" => M.cuts.drawing D
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W
local notation "oldGraph" => OrderedEdgeCuts.graph (SweptWindowSubdivision.cuts M) G
local notation "originalRow" => M.originalHalfEdgeRow edges
local notation "name" => M.bodyTreeSiteName site edges

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
