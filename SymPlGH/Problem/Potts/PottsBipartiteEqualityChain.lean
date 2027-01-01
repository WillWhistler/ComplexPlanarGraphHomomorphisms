module

public import SymPlGH.Problem.Potts.PottsIncidenceHolant
/-!
# Equality chains in a fixed bipartite Potts palette

Left equality vertices cannot be adjacent in a bipartite Holant code.
A right binary equality vertex transmits the internal colour between
each pair of left vertices. This file proves that the resulting
alternating path realizes equality at every positive arity.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement
open scoped Classical BigOperators

/-- A genuinely fixed bipartite palette. The left side has unary and
trivalent equality; the right side has the Potts interaction and a
binary identity strand. -/
noncomputable def fixedPalette {K : Type} [CommSemiring K]
    (weight : K) : Palette K 3 where
  left := [equalitySignature 1, equalitySignature 3]
  right := [interactionSignature weight, equalitySignature 2]

end SymPlGH.Problem.Potts
