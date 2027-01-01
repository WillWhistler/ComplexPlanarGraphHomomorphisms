module

public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpeningLast

/-!
# Visible gluing of a final adjacent pair with a surviving port

The actual free-strand opener makes final-pair gluing descend to the
actual-context visible quotient at every positive output width. The
binary visible closure handles the zero-output-width case.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram

variable {F : Type} [Field F] {d : ℕ}

/-- The port before the final pair when at least one port survives. -/
def lastPairThird (k : ℕ) : Fin ((k + 1) + 2) :=
  ⟨k, by omega⟩

end SymPlGH.Bridge
