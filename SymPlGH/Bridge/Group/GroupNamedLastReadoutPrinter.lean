module

public import SymPlGH.Bridge.Palette.PaletteLastFirstPositiveNegativeJoinPrinter
public import SymPlGH.Bridge.Palette.PaletteAnyWidthLastFirstJoinPrinter
public import SymPlGH.Bridge.Group.GroupNamedActualRecordCore
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
/-!
# Source-paid final readout join from the fixed named core

For each fixed prefix width, the neutral-cable readout is a literal
fixed gadget code. The standard last-to-first join printer attaches
it to the final positive host port with exact output-code equality.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

theorem readoutWord_cons (N : ℕ) :
    positiveTailMergedWord N =
      Fin.cons false (fun _ : Fin (N+1) => true) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [positiveTailMergedWord]
  | succ j => simp [positiveTailMergedWord]

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

/-- One program handles every input-selected retained prefix width.
The source code includes the full host gadget and no auxiliary width
field. -/
noncomputable def anyWidthLastReadoutGadgetPrinter
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PositiveAnyWidthGadget F d) (AnyWidthGadget F d)
      (positiveAnyWidthGadgetBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) :=
  positiveAnyWidthLastFirstJoinGadgetPrinter
    (core.readout.relabelColour (readoutWord_cons (k+1)))
    signatureEncoding

end GroupNamedActualRecordCore

end SymPlGH.Bridge
