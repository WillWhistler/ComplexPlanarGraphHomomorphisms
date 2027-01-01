module

public import SymPlGH.Bridge.Palette.PaletteAnyWidthBlockOperatorPrinter
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
public import SymPlGH.Bridge.Palette.PaletteFourFanHub
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
/-!
# Uniform raw-backed last-port rotation

The physical one-port block swap is one cyclic rotation of the
complete ordered gadget.  Its proof-level boundary casts and colour
retyping add no bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

end SymPlGH.Bridge
