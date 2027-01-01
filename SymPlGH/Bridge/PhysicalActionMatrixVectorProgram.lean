module

public import SymPlGH.Statement.FieldListDotProductProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# One costed exact-field action-table application

The physical action table is a framed row list, and the current
feature vector is another framed list. One retained-vector loop
computes a field dot product for every table row. This is the
machine kernel for positive-word feature rows; table restriction,
word iteration, and prefix-height bounds are separate obligations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A standard-TM2 row action. A short vector contributes zeros at
missing columns, exactly as in the supplied field dot-product
program. -/
noncomputable def physicalActionMatrixVectorProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K × List (List P.K)) (List P.K)
      (prodBitEncoding
        (listBitEncoding P.bitEncoding)
        (listBitEncoding (listBitEncoding P.bitEncoding)))
      (listBitEncoding P.bitEncoding) :=
  retainedWordRow
    (P.fieldListDotProductProgram.comp
      (swapProduct (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding)))

/-- The matrix-vector program multiplies a matrix by a vector. -/
@[simp] theorem physicalActionMatrixVectorProgram_run
    {d : ℕ} (P : Presentation d)
    (vector : List P.K) (rows : List (List P.K)) :
    (physicalActionMatrixVectorProgram P).run (vector, rows) =
      rows.map (fun row =>
        P.fieldListDotProductProgram.run (row, vector)) := by
  simp [physicalActionMatrixVectorProgram]

end SymPlGH.Bridge
