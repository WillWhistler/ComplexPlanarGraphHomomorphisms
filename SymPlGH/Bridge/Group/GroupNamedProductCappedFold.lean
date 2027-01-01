module

public import SymPlGH.Bridge.Group.GroupNamedTotalProductMovePrinter
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductStep
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Source-paid bounded physical product fold

The total product client consumes one framed unit marker per named
actual product-box move.  The public unary cap bounds all intermediate
raw-backed words.  On a physical host with a nonempty untouched record
prefix, every intended step is in the valid width≥3 branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- One total source-paid physical product move as a threaded fold
client. The marker carries no data beyond one requested step. -/
noncomputable def namedProductMoveClient
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (AnyWidthGadget F d × Unit) (AnyWidthGadget F d)
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unitBitEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) :=
  (totalNamedProductMovePrinter core signatureEncoding).comp
    (projectFirst (anyWidthGadgetBitEncoding signatureEncoding)
      unitBitEncoding)

/-- The product move client performs one total product move. -/
@[simp] theorem namedProductMoveClient_run
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : AnyWidthGadget F d) :
    (namedProductMoveClient core signatureEncoding).run
      (host, ()) = totalNamedProductMove core signatureEncoding host := by
  rfl

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

end SymPlGH.Bridge
