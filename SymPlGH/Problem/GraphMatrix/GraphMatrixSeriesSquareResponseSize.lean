module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixOneZeroTwoStateSquare
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFiberAlgebra
public import SymPlGH.Complexity.SizeRelation
public import Mathlib.Tactic

/-!
# Source-paid response size for a series-square query

One source edge contributes one new vertex and two target edges.
For a fixed natural two-state matrix, the binary oracle answer has
linear length in the complete checked source word. The singleton
transcript has the same bound up to its framing bits.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity

/-- The series square code adds one vertex per edge. -/
@[simp] theorem seriesSquareCode_vertexCount (source : Code) :
    (seriesSquareCode source).val.variableCount =
      source.val.variableCount + (edgesOfCode source).length := rfl

/-- The series square code has two constraints per edge. -/
@[simp] theorem seriesSquareCode_edgeCount (source : Code) :
    (seriesSquareCode source).val.constraints.length =
      2 * (edgesOfCode source).length := by
  simp [seriesSquareCode, ofEdges]

end SymPlGH.Problem.GraphMatrix
