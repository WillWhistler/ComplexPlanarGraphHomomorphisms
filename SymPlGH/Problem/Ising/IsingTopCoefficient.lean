module

public import SymPlGH.Problem.Ising.IsingComplexAlgorithm
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import PlanarHom.MaterializedPolynomialCoefficientMachines

/-!
# The top Ising coefficient and the zero-diagonal interaction

The coefficient at the number of edge occurrences counts exactly the
proper two-colour assignments. This includes loops, repeated edges and
isolated vertices. The materialized interpolation table already contains
the samples needed to recover that coefficient.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open scoped BigOperators

local instance (K : Type) : DecidableEq K := Classical.decEq K

end SymPlGH.GHStatement
