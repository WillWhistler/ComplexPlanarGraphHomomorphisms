module

public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
/-!
# Actual compact state at every stored-row prefix

Before any candidate in a generated positive-word round, each
prefix of the accepted-row list is attained by replaying a prefix of
the already tested words. Its accepted samples therefore lie before
the candidate, and its pivots remain in the supplied coordinate
order. This supplies the algebraic state required by a physical
fold-prefix realization.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH

variable {F I A : Type}
  [Field F] [DecidableEq F] [DecidableEq A]

end SymPlGH.Bridge
