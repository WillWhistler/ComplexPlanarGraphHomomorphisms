module

public import SymPlGH.Problem.Ising.IsingTopCoefficient

/-!
# Exact planar GH evaluation for zero-diagonal Boolean interactions

The coefficient machine extracts the top coefficient from the same
rational FKT sample table as the algebraic Ising evaluator. Uniform
edge scaling then supplies any fixed off-diagonal weight, including
zero. All machines use the official graph and fixed-field codecs.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

local instance (K : Type) : DecidableEq K := Classical.decEq K

end SymPlGH.GHStatement
