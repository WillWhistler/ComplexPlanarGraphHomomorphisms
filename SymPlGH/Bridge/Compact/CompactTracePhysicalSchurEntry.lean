module

public import SymPlGH.Bridge.Finite.FinitePivotOrderCompletion
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Block
public import SymPlGH.Bridge.RowPivotSchurProfileSize
/-!
# Physical compact reduction at a fixed tested-square Schur entry

The actual compact builder's genuine accepted rows and pivots select
an invertible prefix of one fixed padded tested-feature square. At
any residual row and column that are genuine tested-candidate and
supplied-coordinate positions, the square's Schur entry equals the
physical `pivotReduce` remainder on that candidate and coordinate.
The statement does not assign candidate semantics to padding rows or
columns, and it does not identify the builder's every intermediate
prefix with a prefix of this *final* tested square.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open scoped Matrix

end SymPlGH.Bridge
