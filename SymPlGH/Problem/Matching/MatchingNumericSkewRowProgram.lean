module

public import SymPlGH.Problem.Matching.MatchingNumericSkewCellProgram

/-!
# Polynomial-time skew adjacency row

A framed column-index list supplies the physical loop bound. Each
column is paired with a retained row identifier and edge table before
the certified skew-cell program is called.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev MatchingNumericSkewRowProgram.N := natBitEncoding
open MatchingNumericSkewRowProgram
abbrev MatchingNumericSkewRowProgram.NN := prodBitEncoding N N
noncomputable abbrev MatchingNumericSkewRowProgram.edgeEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN P.bitEncoding
noncomputable abbrev MatchingNumericSkewRowProgram.edgeListEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding (edgeEncoding P)
noncomputable abbrev MatchingNumericSkewRowProgram.retainedEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding N (edgeListEncoding P)
noncomputable abbrev rowEntryEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (retainedEncoding P) N

/-- One row of the skew adjacency matrix. -/
def numericSkewRow
    {K : Type} [AddCommGroup K]
    (row : ℕ)
    (edges : List (NumericWeightedEdge K))
    (columns : List ℕ) : List K :=
  columns.map fun column =>
    numericSkewCell (row, column) edges

/-- Standard TM2 client for one retained row and one column index. -/
noncomputable def numericSkewRowEntryProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((ℕ × List (NumericWeightedEdge P.K)) × ℕ)
      P.K
      (rowEntryEncoding P)
      P.bitEncoding := by
  let retained : Program _ _ (rowEntryEncoding P)
      (retainedEncoding P) :=
    projectFirst (retainedEncoding P) N
  let row : Program _ _ (rowEntryEncoding P) N :=
    (projectFirst N (edgeListEncoding P)).comp retained
  let edges : Program _ _ (rowEntryEncoding P)
      (edgeListEncoding P) :=
    (projectSecond N (edgeListEncoding P)).comp retained
  let column : Program _ _ (rowEntryEncoding P) N :=
    projectSecond (retainedEncoding P) N
  exact (numericSkewCellProgram P).comp
    ((row.fanout column).fanout edges)

/-- Running `numericSkewRowEntryProgram` on `((row, edges), column)` returns `numericSkewCell (row,
    column) edges`. -/
@[simp] theorem numericSkewRowEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (row : ℕ)
    (edges : List (NumericWeightedEdge P.K))
    (column : ℕ) :
    (numericSkewRowEntryProgram P).run
        ((row, edges), column) =
      numericSkewCell (row, column) edges := by
  simp [numericSkewRowEntryProgram]

/-- Standard TM2 program for one physical row of skew adjacency. -/
noncomputable def numericSkewRowProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((ℕ × List (NumericWeightedEdge P.K)) × List ℕ)
      (List P.K)
      (prodBitEncoding (retainedEncoding P)
        (listBitEncoding N))
      (listBitEncoding P.bitEncoding) :=
  retainedWordRow (numericSkewRowEntryProgram P)

/-- Running `numericSkewRowProgram` on `((row, edges), columns)` returns `numericSkewRow row edges
    columns`. -/
@[simp] theorem numericSkewRowProgram_run
    {d : ℕ} (P : Presentation d)
    (row : ℕ)
    (edges : List (NumericWeightedEdge P.K))
    (columns : List ℕ) :
    (numericSkewRowProgram P).run
        ((row, edges), columns) =
      numericSkewRow row edges columns := by
  simp [numericSkewRowProgram, numericSkewRow]

end SymPlGH.Problem.Matching
