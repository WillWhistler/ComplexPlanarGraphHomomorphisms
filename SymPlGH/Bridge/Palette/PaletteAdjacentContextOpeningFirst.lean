module

public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpeningLast
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlueSpan
public import SymPlGH.Core.Finite.FiniteBoundaryPairing
public import SymPlGH.Encoding.FinRemoval
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryRotateN

/-!
# Physical context opening for an initial adjacent pair

This is the other endpoint of the arbitrary-position construction.
For ports `0,1`, the opposite-reversed context ends in one equality
strand. Its remaining context ports keep canonical two-deletion order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Encoding.FinRemoval

variable {F : Type} [Field F] {d : ℕ}

/-- The position `0`. -/
def firstPairFirst (n : ℕ) : Fin (n + 2) := ⟨0, by omega⟩

end SymPlGH.Bridge
