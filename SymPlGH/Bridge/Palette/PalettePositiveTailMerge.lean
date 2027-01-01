module

public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue

/-!
# Physical merge of two rightmost positive ports

A mixed product box with boundary word `--+` can be juxtaposed with a
boundary carrying one negative port followed by positive ports. Two
consecutive opposite-colour closures consume the two rightmost positive
host ports and leave one new positive port. All operations are actual
planar palette operations. The two consumed host ports appear in reverse
order at the product box; this order is recorded in the value theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Encoding.FinRemoval
open SymPlGH.Diagram.HalfEdge

variable {F : Type} [Field F] {d : ℕ}

/-- Two negative inputs followed by one positive output. -/
def productBoxWord : Fin 3 → Bool :=
  fun i => decide (i.val = 2)

/-- One negative port and `k` unchanged positive ports, then the merged output. -/
def positiveTailMergedWord (k : ℕ) : Fin (k+2) → Bool :=
  fun i => decide (i.val ≠ 0)

end SymPlGH.Bridge
