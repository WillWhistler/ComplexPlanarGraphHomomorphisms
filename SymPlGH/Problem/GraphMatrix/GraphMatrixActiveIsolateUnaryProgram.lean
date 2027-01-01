module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateCountProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeStateMarkerQueryRowProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid unary isolated-vertex count

The graph's vertex header pays for conversion of the binary isolate count
to unary. This count can be used as the exponent of a fixed-field power.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured

/-- The physically printed isolate count, in unary, bounded by the
declared source vertex count. -/
def printedIsolateCountUnaryProgram :
    Program Code ℕ bitEncoding unaryNatBitEncoding := by
  let raw := boundedBinaryToUnary.comp
    (printedIsolateCountProgram.fanout
      threeStateMarkerVertexCountUnaryProgram)
  exact raw.transport printedIsolateCountProgram.run (by
    intro source
    simp [raw, printedIsolateCountProgram_run])

/-- The unary isolate count program computes the isolate count. -/
@[simp] theorem printedIsolateCountUnaryProgram_run
    (source : Code) :
    printedIsolateCountUnaryProgram.run source =
      printedIsolateCountProgram.run source := rfl

end SymPlGH.Problem.GraphMatrix
