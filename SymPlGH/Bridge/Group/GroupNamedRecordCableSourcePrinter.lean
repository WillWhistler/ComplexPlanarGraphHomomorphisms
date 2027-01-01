module

public import SymPlGH.Bridge.Group.GroupNamedReadoutPassageSourcePrinter
public import SymPlGH.Bridge.Group.GroupSelectedPrefixStageCounts
public import SymPlGH.Bridge.Group.GroupSelectedPrefixRotationPrinter

/-!
# Source-paid actual record-cable extension

The complete positive host code and unary passage count determine
the readout, charged passages, and inner cyclic record cut. The fixed
named core supplies all actual gadget resources.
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

/-- Print one actual record-cable extension. The host width and
passage count physically pay for the inner record rotation. -/
noncomputable def recordCableSourcePrinter
    (hk : 1 ≤ k)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d × ℕ)
      (AnyWidthGadget F d)
      (prodBitEncoding
        (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let hostEncoding := twoPortAnyWidthGadgetBitEncoding signatureEncoding
  let host := projectFirst hostEncoding unaryNatBitEncoding
  let steps := projectSecond hostEncoding unaryNatBitEncoding
  let rawHost := (Program.eraseSubtype gadgetEncoding
    (fun gadget : AnyWidthGadget F d => 1 < gadget.1)).comp host
  let cut := (recordCableInnerCutCountFromHost k
    signatureEncoding).comp (rawHost.fanout steps)
  let series := core.readoutPassageSourcePrinter hk signatureEncoding
  let rawSeries := (Program.eraseSubtype gadgetEncoding
    (fun gadget : AnyWidthGadget F d =>
      ((k+1)+1)+1 ≤ gadget.1)).comp series
  exact (anyWidthRotateNProgramRawBacked signatureEncoding).comp
    (rawSeries.fanout cut)

/-- The fixed passage output and its inner cyclic cut retain at least
two boundary ports on every encoded input. -/
theorem recordCableSourcePrinter_width_two
    (hk : 1 ≤ k)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : TwoPortAnyWidthGadget F d × ℕ) :
    1 < ((core.recordCableSourcePrinter hk
      signatureEncoding).run source).1 := by
  have hwide := ((core.readoutPassageSourcePrinter hk
    signatureEncoding).run source).property
  change 1 < ((core.readoutPassageSourcePrinter hk
    signatureEncoding).run source).val.1
  omega

end GroupNamedActualRecordCore

end SymPlGH.Bridge
