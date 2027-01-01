module

public import SymPlGH.Problem.Ising.IsingTwoLabelTableCorrectness
public import PlanarHom.PromisePolynomialTime

/-!
# Exact polynomial-time two-label planar Ising

For any fixed exact number field and two fixed algebraic off-diagonal
weights, the two-label mixed-code problem has a polynomial-time TM2
algorithm. Its input includes arbitrary planar loops, parallel edge
occurrences and isolated vertices, with no unary occurrences.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

local instance (K : Type) : DecidableEq K := Classical.decEq K

end SymPlGH.GHStatement
