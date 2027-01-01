module

public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Encoding.Rational
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Int.CharZero
public import Mathlib.GroupTheory.DedekindFinite

/-!
# Source-paid rational submatrix gathering

A complete framed rational matrix and two framed lists of numeric row
and column indices determine a rectangular selected submatrix. The
program first gathers source rows and then gathers each selected
column from each retained row. Out-of-range indices have the explicit
zero/empty defaults inherited from framed-list gathering.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalSelectedSubmatrixProgram.Q := ratBitEncoding
open RationalSelectedSubmatrixProgram
abbrev RationalSelectedSubmatrixProgram.QL := listBitEncoding Q
abbrev RationalSelectedSubmatrixProgram.QLL := listBitEncoding QL
abbrev RationalSelectedSubmatrixProgram.NL := listBitEncoding natBitEncoding
abbrev RationalSelectedSubmatrixProgram.Source := prodBitEncoding (prodBitEncoding QLL NL) NL

/-- Print the rational matrix selected by the two physical index
lists. The source rows and both index lists are charged in the input
word, and the output is a complete framed matrix word. -/
noncomputable def rationalSelectedSubmatrixProgram :
    Program ((List (List ℚ) × List ℕ) × List ℕ)
      (List (List ℚ)) Source QLL := by
  let selectedRows :=
    (gatherFramedList QL ([] : List ℚ)).mapFirst NL
  let selectedColumns :
      Program (List ℕ × List (List ℚ))
        (List (List ℚ)) (prodBitEncoding NL QLL) QLL :=
    retainedWordRow
      ((gatherFramedList Q (0 : ℚ)).comp
        (swapProduct NL QL))
  exact selectedColumns.comp
    ((swapProduct QLL NL).comp selectedRows)

/-- The program gathers the submatrix on the selected rows and columns, reading missing entries as
    zero. -/
@[simp] theorem rationalSelectedSubmatrixProgram_run
    (rows : List (List ℚ))
    (rowIndices columnIndices : List ℕ) :
    rationalSelectedSubmatrixProgram.run
      ((rows, rowIndices), columnIndices) =
      rowIndices.map fun row =>
        columnIndices.map fun column =>
          (rows[row]?.getD [])[column]?.getD 0 := by
  simp [rationalSelectedSubmatrixProgram]

end SymPlGH.Complexity.Structured
