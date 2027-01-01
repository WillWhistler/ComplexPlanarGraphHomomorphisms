module

public import SymPlGH.Complexity.Structured.IndexRemovalTwo
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.RationalRowOperationProgram

/-!
# Source-paid deletion of one rational LP column

The physical row frames drive deletion of one binary-indexed entry
from every rational row. The same index deletes one unit column
marker; the right-hand side is retained verbatim. This is a total
standard-TM2 program even on malformed physical sources.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedColumnDeletionProgram.Q := ratBitEncoding
open RationalNormalizedColumnDeletionProgram
abbrev RationalNormalizedColumnDeletionProgram.QL := listBitEncoding Q
abbrev RationalNormalizedColumnDeletionProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedColumnDeletionProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedColumnDeletionProgram.N := natBitEncoding
abbrev RationalNormalizedColumnDeletionProgram.System := prodBitEncoding QLL QL
abbrev RationalNormalizedColumnDeletionProgram.Raw := prodBitEncoding System UL
abbrev RationalNormalizedColumnDeletionProgram.Input := prodBitEncoding Raw N

/-- Delete a specified physical column from every rational row and
from the marker word. The RHS remains unchanged. -/
noncomputable def rationalNormalizedColumnDeletionProgram :
    Program ((((List (List ℚ) × List ℚ) × List Unit) × ℕ))
      ((List (List ℚ) × List ℚ) × List Unit)
      Input Raw := by
  let raw := projectFirst Raw N
  let index := projectSecond Raw N
  let system := (projectFirst System UL).comp raw
  let markers := (projectSecond System UL).comp raw
  let rows := (projectFirst QLL QL).comp system
  let rhs := (projectSecond QLL QL).comp system
  let shorterRows :=
    (retainedWordRow (eraseFramedList Q)).comp
      (index.fanout rows)
  let shorterMarkers := (eraseFramedList unitBitEncoding).comp
    (index.fanout markers)
  exact (shorterRows.fanout rhs).fanout shorterMarkers

/-- The program deletes the given column from every row and one column marker, keeping the
    right-hand side. -/
@[simp] theorem rationalNormalizedColumnDeletionProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) (index : ℕ) :
    rationalNormalizedColumnDeletionProgram.run
      (((rows, rhs), markers), index) =
      ((rows.map fun row => row.eraseIdx index, rhs),
        markers.eraseIdx index) := by
  simp [rationalNormalizedColumnDeletionProgram]

end SymPlGH.Complexity.Structured
