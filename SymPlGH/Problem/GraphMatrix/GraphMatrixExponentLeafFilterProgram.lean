module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafGraphProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafGraph
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerInterpolationPrograms

/-!
# Source-paid repetition count for the row filter

The old graph has `m` edge occurrences and the fixed exponent table
has maximum entry `B`. The physical graph writer uses `m * B + 1`
copies of each private-leaf edge. Every old exponent coefficient up
to `m * B` is then below the repetition threshold.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixExponentLeafFilterProgram.U := unaryNatBitEncoding
open GraphMatrixExponentLeafFilterProgram

/-- Unary, source-paid copy count `m * max(E) + 1`. -/
noncomputable def exponentLeafCopyCountProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program Code ℕ bitEncoding U :=
  successorUnary.comp
    (independentSetSourceEdgeCountProgram.comp
      (exponentGraphPaddingProgram E))

/-- The copy count is the number of edges times the maximal exponent, plus one. -/
@[simp] theorem exponentLeafCopyCountProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) :
    (exponentLeafCopyCountProgram E).run source =
      (edgesOfCode source).length * exponentTableMax E + 1 := by
  simp [exponentLeafCopyCountProgram,
    exponentGraphPaddingProgram_run,
    fullSupportParallelEdgeCode, ofEdges,
    parallelEdgeCopies_length]

/-- The complete row-filter graph is a standard-TM2 output of the
original checked graph word. -/
noncomputable def exponentLeafFilterGraphProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program Code Code bitEncoding bitEncoding :=
  exponentLeafGraphCodeProgram.comp
    ((Program.identity bitEncoding).fanout
      (exponentLeafCopyCountProgram E))

/-- The leaf filter program computes the exponent leaf graph. -/
@[simp] theorem exponentLeafFilterGraphProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) :
    (exponentLeafFilterGraphProgram E).run source =
      exponentLeafCode (edgesOfCode source)
        ((edgesOfCode source).length * exponentTableMax E + 1) := by
  simp [exponentLeafFilterGraphProgram]

end SymPlGH.Problem.GraphMatrix
