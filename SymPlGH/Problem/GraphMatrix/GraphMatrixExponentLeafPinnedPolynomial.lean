module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafGraph
/-!
# Pinned repeated-leaf polynomial

Pins constrain old vertices; private leaves remain unpinned. The
compatibility predicate is stated independently of a physical pin
encoding so the coefficient identity applies to repeated and
conflicting pins as well as the empty pin row.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- A list of singleton pins, allowing repeated or conflicting entries. -/
def ExponentPinCompatible {n d : ℕ}
    (pins : List (Fin n × Fin d))
    (old : Fin n → Fin d) : Prop :=
  ∀ pin ∈ pins, old pin.1 = pin.2

end SymPlGH.Problem.GraphMatrix
