module

public import SymPlGH.Bridge.Group.GroupNamedReadoutShiftSourcePrinter
public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageSourcePrinter

/-!
# Source-paid readout and charged-passage series

A positive host with at least two ports receives the fixed actual
neutral readout. The surviving physical port is rotated to the front,
then a unary number of fixed actual charged passages are printed. The
intermediate width certificates carry no encoded bits.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- A complete varying-width gadget with at least two physical
boundary ports. -/
abbrev TwoPortAnyWidthGadget (F : Type) (d : ℕ) :=
  {gadget : AnyWidthGadget F d // 1 < gadget.1}

/-- The bit encoding of `TwoPortAnyWidthGadget F d`. -/
noncomputable def twoPortAnyWidthGadgetBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (TwoPortAnyWidthGadget F d) :=
  BitEncoding.restrict (anyWidthGadgetBitEncoding signatureEncoding)
    (fun gadget => 1 < gadget.1)

/-- Forget the stronger width bound while retaining the same complete
encoded gadget word. -/
noncomputable def twoPortToPositiveProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d)
      (PositiveAnyWidthGadget F d)
      (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
      (positiveAnyWidthGadgetBitEncoding signatureEncoding) := by
  let erased := Program.eraseSubtype
    (anyWidthGadgetBitEncoding signatureEncoding)
    (fun gadget : AnyWidthGadget F d => 1 < gadget.1)
  exact erased.certifyOutput (by
    intro host
    change 0 < host.val.1
    have htwo := host.property
    omega)

/-- The readout and physical cut leave enough room for the fixed
charged-passage gate. -/
theorem rotatedReadout_twoPort_wide
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : TwoPortAnyWidthGadget F d) :
    ((k+1)+1)+1 ≤
      ((core.rotatedLastReadoutGadgetPrinter signatureEncoding).run
        ((twoPortToPositiveProgram signatureEncoding).run host)).1 := by
  have hwidth := core.rotatedLastReadoutGadgetPrinter_width
    signatureEncoding ((twoPortToPositiveProgram signatureEncoding).run host)
  change ((core.rotatedLastReadoutGadgetPrinter signatureEncoding).run
      ((twoPortToPositiveProgram signatureEncoding).run host)).1 =
      host.val.1 + (k+1) at hwidth
  have htwo := host.property
  omega

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

/-- One standard-TM2 program prints the actual readout and an
input-selected number of charged passage gates. -/
noncomputable def readoutPassageSourcePrinter
    (hk : 1 ≤ k)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d × ℕ)
      (PositiveBlockHostInput F d ((k+1)+1))
      (prodBitEncoding
        (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      (positiveBlockHostInputBitEncoding ((k+1)+1)
        signatureEncoding) := by
  let hostEncoding := twoPortAnyWidthGadgetBitEncoding signatureEncoding
  let host := projectFirst hostEncoding unaryNatBitEncoding
  let steps := projectSecond hostEncoding unaryNatBitEncoding
  let prepared := (core.rotatedLastReadoutGadgetPrinter
    signatureEncoding).comp (twoPortToPositiveProgram signatureEncoding)
  let typed := prepared.certifyOutput
    (predicate := fun gadget : AnyWidthGadget F d =>
      ((k+1)+1)+1 ≤ gadget.1) (by
    intro source
    exact rotatedReadout_twoPort_wide core signatureEncoding source)
  exact (cyclicLeftPassageSourcePrinter k R hk core.charged
    signatureEncoding).comp ((typed.comp host).fanout steps)

end GroupNamedActualRecordCore

end SymPlGH.Bridge
