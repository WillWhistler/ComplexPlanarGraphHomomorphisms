module

public import SymPlGH.Bridge.Group.GroupNamedActualRecordCore
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Bridge.Palette.PaletteAnyWidthProductMovePrinter

/-!
# Uniform physical product move from one fixed named core

The named core's actual multiplication box is a fixed literal gadget.
The input-width product printer attaches it to a positive host and
prints the exact complete raw-backed code of the physical move.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

/-- The program printing the product move of any width from a three-port core. -/
noncomputable def anyWidthProductMovePrinter
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ThreePortAnyWidthGadget F d) (AnyWidthGadget F d)
      (threePortAnyWidthGadgetBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) :=
  anyWidthProductMoveGadgetPrinter core.box signatureEncoding

end GroupNamedActualRecordCore

end SymPlGH.Bridge
