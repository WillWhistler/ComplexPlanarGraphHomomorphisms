module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafPinnedCode
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerPolynomial
public import SymPlGH.Problem.GraphMatrix.GraphMatrixProductFiberMomentCorrect
public import Mathlib.LinearAlgebra.Lagrange
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafValue

/-!
# Parallel-edge samples with singleton pins

Repeating each ordered edge leaves the checked pin row unchanged. The
power-table value on that pinned graph samples the pinned exponent
polynomial at the corresponding power of the base.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Repeat all graph edges and retain the complete typed pin row. -/
def pinnedParallelEdgeCode {d : ℕ}
    (source : PinnedGraphCode d) (copies : ℕ) :
    PinnedGraphCode d :=
  pinnedGraphCodeOfRows
    (fullSupportParallelEdgeCode source.val.1 copies)
    source.pins

/-- The graph of the pinned parallel edge code is the parallel edge code of the graph. -/
@[simp] theorem pinnedParallelEdgeCode_graph
    {d : ℕ} (source : PinnedGraphCode d) (copies : ℕ) :
    (pinnedParallelEdgeCode source copies).val.1 =
      fullSupportParallelEdgeCode source.val.1 copies := rfl

/-- The parallel edge code keeps the pins. -/
@[simp] theorem pinnedParallelEdgeCode_pins
    {d : ℕ} (source : PinnedGraphCode d) (copies : ℕ) :
    (pinnedParallelEdgeCode source copies).pins =
      source.pins :=
  pinnedGraphCodeOfRows_pins _ _

end SymPlGH.Problem.GraphMatrix
