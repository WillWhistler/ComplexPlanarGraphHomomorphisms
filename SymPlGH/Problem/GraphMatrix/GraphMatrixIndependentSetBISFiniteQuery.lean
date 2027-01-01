module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetCenterRecoveryProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterInterpolation
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterResponseSize
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterQueryRowProgram
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Nonadaptive reduction from ordinary independent sets to bipartite independent sets

The checked graph-matrix source counts independent sets with the fixed
two-state NAND matrix. Its ordered queries are the degree-two-center
bipartite graphs at exponents `0, ..., m`, where `m` is the number of
stored source edge occurrences. Recovery reads the constant coefficient
of the rational interpolant. The query and recovery stages have
standard two-tape bit-machine programs.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Reduction.Exact

/-- Independent-set counting on an arbitrary checked ordinary graph
word, including loops, repeated edges, and declared isolates. -/
def ordinaryIS (source : Code) : ℕ :=
  value independentSetNAND source

end SymPlGH.Problem.GraphMatrix
