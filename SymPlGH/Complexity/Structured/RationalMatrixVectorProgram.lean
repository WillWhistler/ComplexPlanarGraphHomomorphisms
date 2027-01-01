module

public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Source-paid rational matrix-vector multiplication

The row and vector are physically framed. Missing vector entries are
read as zero, so the program is total on unequal list lengths. The
finite typed theorem identifies equal-length input with ordinary
rational matrix multiplication.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixVectorProgram.Q := ratBitEncoding
open RationalMatrixVectorProgram
abbrev RationalMatrixVectorProgram.QL := listBitEncoding Q
abbrev RationalMatrixVectorProgram.QLL := listBitEncoding QL
abbrev RationalMatrixVectorProgram.Input := prodBitEncoding QLL QL

private theorem rationalMultiplication_run_fun :
    rationalMultiplication.run =
      fun pair : ℚ × ℚ => pair.1 * pair.2 := by
  funext ⟨first, second⟩
  exact rationalMultiplication_run first second

/-- Sum entrywise rational products of a framed pair of rows. -/
noncomputable def rationalDotProductProgram :
    Program (List ℚ × List ℚ) ℚ
      (prodBitEncoding QL QL) Q :=
  rationalListSum.comp
    ((mapFramedList rationalMultiplication).comp
      (zipFramedListsWithDefault Q Q 0))

/-- The program computes the dot product, reading missing vector entries as zero. -/
@[simp] theorem rationalDotProductProgram_run
    (row vector : List ℚ) :
    rationalDotProductProgram.run (row, vector) =
      ((row.mapIdx fun index value =>
        (value, vector[index]?.getD 0)).map
          (fun entry => entry.1 * entry.2)).sum := by
  simp [rationalDotProductProgram, rationalMultiplication_run_fun]

/-- For equal lengths, the program computes the dot product of two rational vectors. -/
theorem rationalDotProductProgram_run_eq_zip
    (row vector : List ℚ)
    (hlength : row.length = vector.length) :
    rationalDotProductProgram.run (row, vector) =
      ((row.zip vector).map
        (fun entry => entry.1 * entry.2)).sum := by
  simp only [rationalDotProductProgram, Program.comp_run,
    mapFramedList_run, rationalListSum_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    Q Q 0 row vector hlength]
  rw [rationalMultiplication_run_fun]

/-- Multiply each physical matrix row by one retained rational
vector. -/
noncomputable def rationalMatrixVectorProgram :
    Program (List (List ℚ) × List ℚ) (List ℚ)
      Input QL := by
  let rowClient := rationalDotProductProgram.comp
    (swapProduct QL QL)
  exact (retainedWordRow rowClient).comp
    (swapProduct QLL QL)

/-- The program computes the matrix-vector product row by row. -/
@[simp] theorem rationalMatrixVectorProgram_run
    (rows : List (List ℚ)) (vector : List ℚ) :
    rationalMatrixVectorProgram.run (rows, vector) =
      rows.map fun row =>
        rationalDotProductProgram.run (row, vector) := by
  simp [rationalMatrixVectorProgram]

/-- Read one column from every physically present rational row. -/
noncomputable def rationalColumnProgram :
    Program (List (List ℚ) × ℕ) (List ℚ)
      (prodBitEncoding QLL natBitEncoding) QL :=
  (retainedWordRow (selectFramedListGetD Q 0)).comp
    (swapProduct QLL natBitEncoding)

/-- The program extracts a column of the matrix, reading missing entries as zero. -/
@[simp] theorem rationalColumnProgram_run
    (rows : List (List ℚ)) (column : ℕ) :
    rationalColumnProgram.run (rows, column) =
      rows.map fun row => row[column]?.getD 0 := by
  simp [rationalColumnProgram]

end SymPlGH.Complexity.Structured
