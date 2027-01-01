module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedCode

/-!
# Repeated-leaf construction on checked pinned graph codes

The old graph vertices retain their numeric indices. A pinned source
therefore carries its complete physical pin row into the augmented
graph while the new private leaves remain unpinned.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Augment the checked graph and retain all singleton pins on old
vertices in their original order. -/
def exponentLeafPinnedCode {d : ℕ}
    (source : PinnedGraphCode d) (copies : ℕ) :
    PinnedGraphCode d :=
  pinnedGraphCodeOfRows
    (exponentLeafCode (edgesOfCode source.val.1) copies)
    (source.pins.map fun pin =>
      (exponentLeafOldVertex pin.1, pin.2))

/-- The graph of the exponent leaf pinned code is the exponent leaf code of the source edges with
    the given number of copies. -/
@[simp] theorem exponentLeafPinnedCode_graph
    {d : ℕ} (source : PinnedGraphCode d) (copies : ℕ) :
    (exponentLeafPinnedCode source copies).val.1 =
      exponentLeafCode (edgesOfCode source.val.1) copies := rfl

/-- The pins of the exponent leaf pinned code are the source pins, with each vertex sent to its old
    vertex in the exponent leaf code. -/
@[simp] theorem exponentLeafPinnedCode_pins
    {d : ℕ} (source : PinnedGraphCode d) (copies : ℕ) :
    (exponentLeafPinnedCode source copies).pins =
      source.pins.map fun pin =>
        (exponentLeafOldVertex pin.1, pin.2) := by
  exact pinnedGraphCodeOfRows_pins _ _

/-- A source-specific copy count above every old edge exponent. -/
def exponentLeafPinnedFilterCode
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) : PinnedGraphCode d :=
  exponentLeafPinnedCode source
    ((edgesOfCode source.val.1).length * exponentTableMax E + 1)

end SymPlGH.Problem.GraphMatrix
