module

public import SymPlGH.Bridge.Group.GroupActualFaceLensFirstReadoutSourcePrinter
public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageStepPrinter
public import SymPlGH.Bridge.Palette.PaletteAnyWidthPositiveNegativeStepPrinter

/-!
# Source-paid charged passage through one face-lens cable

The host code pays for its boundary width. The machine computes the
nonempty suffix length, rotates it across the cut, applies the fixed
actual charged gate, and restores the cable block at the front.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

end SymPlGH.Bridge
