module

public import SymPlGH.Bridge.Group.GroupNamedPrefixProductSourcePrinter
public import SymPlGH.Bridge.Group.GroupActualFaceLensConjugationReadout
public import SymPlGH.Bridge.Palette.PaletteAnyWidthRotateLastPortPrinter
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-paid physical face-lens cradle

The input is the complete code of the original positive tensor. The
prefix-and-product printer constructs its physical record, after
which one fixed inversion cup is appended and the boundary is rotated.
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

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

end GroupNamedActualRecordCore

end SymPlGH.Bridge
