module

public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Print the ordered incidence rows with one added port at odd vertices

The printed odd vertex roster supplies the rank in each added flag.
The row scan preserves every original occurrence and appends the new
flag last. It traverses the given frames without expanding a binary count.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

abbrev NumericOddBoundaryRowsProgram.N := natBitEncoding
open NumericOddBoundaryRowsProgram
abbrev NumericOddBoundaryRowsProgram.LN := listBitEncoding N
private abbrev LLN := listBitEncoding LN
abbrev NumericOddBoundaryRowsProgram.NN := prodBitEncoding N N
abbrev NumericOddBoundaryRowsProgram.B := boolBitEncoding

/-- A row of original edge indices with endpoint bits. -/
abbrev NumericIncidenceRow := List (ℕ × Bool)

/-- The bit encoding of an incidence row: a list of numbered, flagged ports. -/
abbrev numericIncidenceRowBits := listBitEncoding (prodBitEncoding N B)
/-- The bit encoding of lists of incidence rows. -/
abbrev numericIncidenceRowsBits := listBitEncoding numericIncidenceRowBits

abbrev NumericOddBoundaryRowsProgram.Row := numericIncidenceRowBits
abbrev NumericOddBoundaryRowsProgram.Rows := numericIncidenceRowsBits
abbrev NumericOddBoundaryRowsProgram.IndexedRow := prodBitEncoding N Row

/-- Print the zero-based vertex indices whose original rows have odd length. -/
noncomputable def numericOddRowIndicesProgram :
    Program (List NumericIncidenceRow) (List ℕ) Rows LN := by
  let isOdd := parity.comp ((lengthFramedList _).comp (projectSecond N Row))
  exact (mapFramedList (projectFirst N Row)).comp
    ((filterFramedList isOdd).comp (enumerateFramedList Row))

/-- The odd row program lists the indices of the rows of odd length. -/
@[simp] theorem numericOddRowIndicesProgram_run (rows : List NumericIncidenceRow) :
    numericOddRowIndicesProgram.run rows =
      ((rows.mapIdx fun i row => (i,row)).filter
        (fun entry => decide (entry.2.length % 2 = 1))).map Prod.fst := by
  simp [numericOddRowIndicesProgram]
  rfl

/-- Encode a physical flag using the edge number and endpoint bit. -/
noncomputable def numericPackedFlagProgram :
    Program (ℕ × Bool) ℕ (prodBitEncoding N B) N := by
  let edge := projectFirst N B
  let upper := twoMulAddOne.comp edge
  let lower := add.comp (edge.fanout edge)
  exact (selectByBool N).comp ((projectSecond N B).fanout (upper.fanout lower))

/-- Running `numericPackedFlagProgram` on `(edge,side)` returns `2 * edge + side.toNat`. -/
@[simp] theorem numericPackedFlagProgram_run (edge : ℕ) (side : Bool) :
    numericPackedFlagProgram.run (edge,side) = 2 * edge + side.toNat := by
  cases side <;> simp [numericPackedFlagProgram, two_mul]

abbrev NumericOddBoundaryRowsProgram.RowContext := prodBitEncoding N LN

/-- Expand one ordered row at its original vertex number. -/
noncomputable def numericOddPortRowProgram :
    Program ((ℕ × List ℕ) × (ℕ × NumericIncidenceRow)) (List ℕ)
      (prodBitEncoding RowContext IndexedRow) LN := by
  let context := projectFirst RowContext IndexedRow
  let entry := projectSecond RowContext IndexedRow
  let numEdges := (projectFirst N LN).comp context
  let odds := (projectSecond N LN).comp context
  let index := (projectFirst N Row).comp entry
  let row := (projectSecond N Row).comp entry
  let rank := (firstIndexFramedList N).comp (index.fanout odds)
  let newEdge := add.comp (numEdges.fanout rank)
  let newFlag := add.comp (newEdge.fanout newEdge)
  let oldFlags := (mapFramedList numericPackedFlagProgram).comp row
  let appended := (appendFramedList N).comp (oldFlags.fanout ((singletonFramedList N).comp newFlag))
  let isOdd := parity.comp ((lengthFramedList _).comp row)
  exact (selectByBool LN).comp (isOdd.fanout (appended.fanout oldFlags))

@[simp] theorem numericOddPortRowProgram_run (edges : ℕ) (odds : List ℕ)
    (index : ℕ) (row : NumericIncidenceRow) :
    numericOddPortRowProgram.run ((edges,odds),(index,row)) =
      row.map (fun d => 2 * d.1 + d.2.toNat) ++
        if row.length % 2 = 1 then [2 * (edges + odds.idxOf index)] else [] := by
  have packed (d : ℕ × Bool) : numericPackedFlagProgram.run d = 2 * d.1 + d.2.toNat :=
    numericPackedFlagProgram_run d.1 d.2
  by_cases odd : row.length % 2 = 1 <;>
    simp [numericOddPortRowProgram,packed,two_mul,odd]

/-- The external endpoints occur in the same order as the printed odd row ranks. -/
noncomputable def numericOddBoundaryFlagsProgram :
    Program (ℕ × List ℕ) (List ℕ) (prodBitEncoding N LN) LN := by
  let rank := (projectFirst N N).comp (projectSecond N NN)
  let numEdges := projectFirst N NN
  exact indexedRetainedWordRow (twoMulAddOne.comp (add.comp (numEdges.fanout rank)))

/-- The odd boundary flags are numbered after the edge flags. -/
@[simp] theorem numericOddBoundaryFlagsProgram_run (edges : ℕ) (odds : List ℕ) :
    numericOddBoundaryFlagsProgram.run (edges,odds) =
      odds.mapIdx (fun i _ => 2 * (edges + i) + 1) := by
  simp [numericOddBoundaryFlagsProgram]

end SymPlGH.Source
