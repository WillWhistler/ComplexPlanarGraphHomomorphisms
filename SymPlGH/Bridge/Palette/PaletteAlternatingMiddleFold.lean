module

public import SymPlGH.Bridge.Palette.PaletteAlternatingFourUnits
public import SymPlGH.Bridge.Palette.PaletteOperatorBoundary

/-!
# Alternating colours under nested planar gluing

The two-strand bipartite operator uses alternating boundary colours.
Nested gluing removes adjacent opposite-coloured ports in pairs.
Deleting such a pair preserves the alternating word on every surviving
port. This module supplies the palette certificate for that operation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open SymPlGH.Encoding.IndexRemoval

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}

namespace PaletteFlagGadget

variable {n : ℕ} {gadget : OrderedGadget F d n}

/-- Casting the port count of a flag gadget reindexes its typed colours along the cast. -/
theorem typedColour_castPortCount_general
    {m : ℕ} (cert : PaletteFlagGadget palette gadget)
    (hcount : n = m) :
    (cert.castPortCount hcount).typedColour =
      cert.typedColour ∘ Fin.cast hcount.symm := by
  cases hcount
  rfl

end PaletteFlagGadget

end SymPlGH.Bridge
