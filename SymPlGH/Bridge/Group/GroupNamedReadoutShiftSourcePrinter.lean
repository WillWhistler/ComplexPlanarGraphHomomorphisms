module

public import SymPlGH.Bridge.Group.GroupNamedLastReadoutPrinter
public import SymPlGH.Bridge.Group.GroupActualFirstPassageAfterReadout
public import SymPlGH.Bridge.Palette.PaletteAnyWidthRotateLastPortPrinter

/-!
# Named neutral readout and physical cut

The fixed actual readout is joined to the last positive port of a
source-paid host. A single raw-backed external rotation then moves
the surviving physical tail to the front for charged passage.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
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

omit [Group G] [Field F] in
private theorem toLabelledCode_castPortCount
    {m n : ℕ} (h : m = n)
    (gadget : OrderedGadget F d m) :
    (gadget.castPortCount h).toLabelledCode =
      gadget.toLabelledCode := by
  cases h
  rfl

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

/-- Append the fixed actual neutral readout, then rotate the last
physical port through the outer boundary cut. -/
noncomputable def rotatedLastReadoutGadgetPrinter
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PositiveAnyWidthGadget F d) (AnyWidthGadget F d)
      (positiveAnyWidthGadgetBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) :=
  (anyWidthRotateProgramRawBacked signatureEncoding).comp
    (core.anyWidthLastReadoutGadgetPrinter signatureEncoding)

/-- The fixed readout contributes `k+1` surviving boundary ports;
the physical rotation preserves that width. -/
theorem rotatedLastReadoutGadgetPrinter_width
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : PositiveAnyWidthGadget F d) :
    ((core.rotatedLastReadoutGadgetPrinter signatureEncoding).run host).1 =
      host.val.1 + (k+1) := by
  change ((core.anyWidthLastReadoutGadgetPrinter
    signatureEncoding).run host).1 = _
  rw [GroupNamedActualRecordCore.anyWidthLastReadoutGadgetPrinter,
    positiveAnyWidthLastFirstJoinGadgetPrinter_run]
  unfold lastFirstClosureRequest AnyWidthOffsetClosureRequest.close
    AnyWidthOffsetClosureRequest.toPairRequest
    AnyWidthPairClosureRequest.close
  change (host.val.1 + (((k+1)+1)+1) - 2) = host.val.1 + (k+1)
  omega

end GroupNamedActualRecordCore

end SymPlGH.Bridge
