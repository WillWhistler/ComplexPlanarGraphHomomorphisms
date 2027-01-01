module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivEncodedSource
public import SymPlGH.Core.Finite.FiniteConjugateMomentGrouping

/-!
# Weight-fiber moments for canonical two-equivalence sources

Entrywise matrix powers turn each compatible assignment weight into
the corresponding scalar power. The collision-aware finite
moment theorem then groups assignments by exact product value. This
is the semantic interpolation equation.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators Matrix

private abbrev Assignment
    (input : TwoEquivCode) (k l : ℕ) :=
  Fin input.val.1.val.variableCount → Fin k × Fin l

end SymPlGH.Problem.GraphMatrix
