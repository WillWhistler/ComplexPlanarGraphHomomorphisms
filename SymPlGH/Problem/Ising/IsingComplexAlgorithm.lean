module

public import SymPlGH.Problem.Ising.IsingParallelTableCorrectness

/-!
# Exact polynomial-time planar zero-field Ising over a fixed number field

The fixed rational Fisher/FKT machine supplies polynomially many
parallel-edge samples. Costed field powers and materialized Lagrange
recovery evaluate the edge-weight polynomial at any fixed algebraic
weight. The public input and answer words are the GH challenge codecs.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

local instance (K : Type) : DecidableEq K := Classical.decEq K

end SymPlGH.GHStatement
