module

public import SymPlGH.Bridge.Group.GroupActualFaceLensCradleSourcePrinter
public import SymPlGH.Bridge.Group.GroupSelectedPrefixRotationPrinter
public import SymPlGH.Bridge.Group.GroupNamedLastReadoutPrinter
public import SymPlGH.Bridge.Palette.PaletteAnyWidthLastFirstJoinPrinter
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Source-paid base readout for the face lens

Two boundary rotations position the first cup leg for one fixed actual
neutral readout. The first rotation count is computed from the encoded
host width; the second count depends only on the fixed cable width.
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
