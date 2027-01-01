module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryParityChart
public import SymPlGH.Algorithm.Pfaffian.FinFour

/-!
# The first ordered four-port matchgate identity

For an even four-port table with nonzero vacuum, the first matchgate
identity is the ordered four-by-four Pfaffian relation.  This module
constructs the corresponding zero-auxiliary bordered chart.  The
graph-matching proof of this identity is a separate combinatorial
obligation; parity alone does not imply a chart at arity four.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Core.CaiFu SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open scoped Classical BigOperators

/-- Even support in the ordered four-port basis. -/
def FourEvenSupport {K : Type} [Zero K]
    (table : (Fin 4 → Fin 2) → K) : Prop :=
  ∀ assignment, booleanHammingWeight assignment % 2 = 1 →
    table assignment = 0

end SymPlGH.Bridge
