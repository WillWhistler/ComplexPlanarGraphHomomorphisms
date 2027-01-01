module

public import SymPlGH.Bridge.Palette.PaletteUnaryCollar

/-!
# Repeated planar unary collars

Close the final ports of an actual ordered boundary one at a time. The
first port remains, and every probe is required to be an actual unary
of the opposite bipartite boundary colour.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- Regard a unary covector as a one-port boundary tensor. -/
def unaryBoundaryValue (probe : Domain d → F) :
    (Fin 1 → Domain d) → F :=
  fun assignment => probe (assignment 0)

end SymPlGH.Bridge
