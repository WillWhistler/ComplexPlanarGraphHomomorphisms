module

public import SymPlGH.Problem.Matching.MatchingNumericSkewEntryProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Polynomial-time skew adjacency cell

The physical list contains one record for every labelled graph edge,
including parallel edges. The standard retained-word row host computes
each signed contribution; the fixed-field list-sum machine combines them.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- The entry of the skew adjacency matrix at a cell: the sum of the edge contributions. -/
def numericSkewCell
    {K : Type} [AddCommGroup K]
    (cell : ℕ × ℕ)
    (edges : List (NumericWeightedEdge K)) : K :=
  (edges.map (numericSkewEdgeTerm cell)).sum

abbrev MatchingNumericSkewCellProgram.N := natBitEncoding
open MatchingNumericSkewCellProgram
abbrev MatchingNumericSkewCellProgram.NN := prodBitEncoding N N
noncomputable abbrev MatchingNumericSkewCellProgram.edgeEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN P.bitEncoding

/-- Compute one exact skew adjacency entry in standard polynomial time,
uniformly in the number of labelled edges. -/
noncomputable def numericSkewCellProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((ℕ × ℕ) × List (NumericWeightedEdge P.K))
      P.K
      (prodBitEncoding NN (listBitEncoding (edgeEncoding P)))
      P.bitEncoding :=
  (P.fieldListSum).comp
    (retainedWordRow (numericSkewEdgeTermProgram P))

/-- Running `numericSkewCellProgram` on `(cell, edges)` returns `numericSkewCell cell edges`. -/
@[simp] theorem numericSkewCellProgram_run
    {d : ℕ} (P : Presentation d)
    (cell : ℕ × ℕ)
    (edges : List (NumericWeightedEdge P.K)) :
    (numericSkewCellProgram P).run (cell, edges) =
      numericSkewCell cell edges := by
  simp [numericSkewCellProgram, numericSkewCell]

/-- Semantic bridge from a physical edge list to the labelled-edge
Pfaffian matrix entry. -/
theorem numericSkewCell_finEdges
    {K : Type} [AddCommGroup K]
    {n e : ℕ}
    (edges : Fin e → Edge K n)
    (row column : Fin n) :
    numericSkewCell (row.val, column.val)
      (List.ofFn fun index : Fin e =>
        (((edges index).source.val,
          (edges index).target.val),
          (edges index).weight)) =
      skewAdjacency edges row column := by
  simp only [numericSkewCell, List.map_ofFn,
    List.sum_ofFn, skewAdjacency]
  apply Finset.sum_congr rfl
  intro index _
  exact numericSkewEdgeTerm_finEdge (edges index) row column

end SymPlGH.Problem.Matching
