module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCapBound

/-!
# Structural budget for a source-paid adjacent crossing

The uniform crossing-placement machine uses exactly the supplied
two-wire actual gadget and one identity strand per untouched wire.
The item-count budget needed by the variable-width capped word host is
therefore linear in the two unary strand counts and the supplied local
crossing's explicit item-count budget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- The raw physical output has exactly four structural entries per
straight identity strand, plus the supplied crossing's entries. -/
theorem actualPaletteAdjacentGeneratorProgramRawBacked_itemCount
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left right : ℕ)
    (crossing : ActualPaletteAnyWidthOperator palette) :
    ((actualPaletteAdjacentGeneratorProgramRawBacked palette
      signatureEncoding).run ((left, right), crossing)).val.2.itemCount =
        4 * left + crossing.val.2.itemCount + 4 * right := by
  change
    (OrderedGadget.horizontalJuxtapose
      (OrderedGadget.horizontalJuxtapose
        (OrderedGadget.identity F d left) crossing.val.2)
      (OrderedGadget.identity F d right)).itemCount = _
  rw [OrderedGadget.itemCount_horizontalJuxtapose,
    OrderedGadget.itemCount_horizontalJuxtapose,
    OrderedGadget.identity_itemCount,
    OrderedGadget.identity_itemCount]

/-- A supplied unary local crossing budget pays for every generated
adjacent crossing on a cable of the indicated width. -/
theorem actualPaletteAdjacentGeneratorProgramRawBacked_itemCount_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left right localBudget : ℕ)
    (crossing : ActualPaletteAnyWidthOperator palette)
    (hlocal : crossing.val.2.itemCount ≤ localBudget) :
    ((actualPaletteAdjacentGeneratorProgramRawBacked palette
      signatureEncoding).run ((left, right), crossing)).val.2.itemCount ≤
        4 * ((left + 2) + right) + localBudget := by
  rw [actualPaletteAdjacentGeneratorProgramRawBacked_itemCount]
  omega

end SymPlGH.Bridge
