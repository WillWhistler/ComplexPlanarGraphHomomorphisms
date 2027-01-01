module

public import SymPlGH.Paper.Example.Defs
public import SymPlGH.Structure.Grid.Ising

/-!
# The partition function is the graph sum of the library

`partitionFunction G M` is the library's graph sum `SymPlGH.Structure.Grid.homSum` of the table of
`M`, over a field.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

/-- The partition function of a matrix over a field is the library's graph sum of its table. -/
theorem homSum_eq_partitionFunction {K V E X : Type} [Field K] [Fintype V] [DecidableEq V]
    [Fintype E] [Fintype X] (G : MultiGraph V E) (B : X → X → K) :
    SymPlGH.Structure.Grid.homSum G B = partitionFunction G (Matrix.of B) :=
  rfl

end SymPlGH.Paper.Example
