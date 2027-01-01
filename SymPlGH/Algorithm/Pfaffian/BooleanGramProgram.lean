module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine
public import SymPlGH.Complexity.Structured.BooleanAlternatingPivot
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Polynomial-time Boolean Gram matrix

A framed matrix of Boolean rows is mapped to all pairwise parity dot
products. The inner and outer row hosts are physical standard-TM2 programs;
the matrix is source-paid and the output is in row-major order.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Pairwise parity dot products, with short rows padded by zero as in
`boolDot`. -/
def booleanGramRows (rows : BooleanMatrix) : BooleanMatrix :=
  rows.map fun row => rows.map fun column => boolDot row column

/-- Standard two-tape polynomial-time construction of the complete
Boolean Gram matrix from a physically framed row list. -/
noncomputable def booleanGramRowsProgram :
    Program BooleanMatrix BooleanMatrix
      booleanMatrixEncoding booleanMatrixEncoding := by
  let rowEncoding := listBitEncoding boolBitEncoding
  let matrixEncoding := booleanMatrixEncoding
  let inner := retainedWordRow boolDotProgram
  let outerClient := inner.comp
    (swapProduct matrixEncoding rowEncoding)
  let outer := retainedWordRow outerClient
  exact (outer.comp (duplicateValue matrixEncoding)).transport
    booleanGramRows (by
      intro rows
      rfl)

/-- The Boolean Gram program computes the Gram rows of a Boolean matrix. -/
@[simp] theorem booleanGramRowsProgram_run
    (rows : BooleanMatrix) :
    booleanGramRowsProgram.run rows = booleanGramRows rows := rfl

/-- The Boolean Gram matrix has as many rows as the input. -/
theorem booleanGramRows_length (rows : BooleanMatrix) :
    (booleanGramRows rows).length = rows.length := by
  simp [booleanGramRows]

end SymPlGH.Algorithm.Pfaffian
