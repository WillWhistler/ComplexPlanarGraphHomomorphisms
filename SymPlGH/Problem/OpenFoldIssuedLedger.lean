module

public import SymPlGH.Problem.Checkerboard.CheckerboardOpenFoldLedger
public import SymPlGH.Problem.Checkerboard.CheckerboardCalibratedReplay
public import SymPlGH.Problem.Checkerboard.CheckerboardMacroPlacement
public import SymPlGH.Problem.Checkerboard.CheckerboardLastWhiteLeaf

/-!
# Pay the decoder from the receipt of the selected fold write
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k a w cols : ℕ}
  (kindBits : BitEncoding Kind)

private abbrev Layout := checkerboardMacroPlacementBits
private abbrev Step := fieldedCheckerboardStepBits
private abbrev Receipt := checkerboardReplayOpenFoldReceiptBits

local notation "Word" => CheckerboardPaidWordState G k Kind a w cols
local notation "WordBits" => checkerboardPaidWordStateBits G k a w cols kindBits
local notation "Plain" => Word × CheckerboardMacroPlacement
local notation "PlainBits" => prodBitEncoding (WordBits) Layout
local notation "Calibrated" => Word × (CheckerboardMacroPlacement × CheckerboardCornerCalibrations G k)
local notation "Table" => checkerboardCornerCalibrationBits G k
local notation "Entered" => prodBitEncoding (prodBitEncoding (WordBits) (prodBitEncoding Layout (Table))) Step
local notation "Ledger" => ScalarLedger G k
local notation "LedgerBits" => scalarLedgerBits G k
local notation "Advance" => Program (Plain × FieldedCheckerboardStep) (Option Plain)
  (prodBitEncoding (PlainBits) Step) (optionBitEncoding (PlainBits))
local notation
    "Scale" => Program CheckerboardReplayOpenFoldReceipt (Option (Ledger)) Receipt (optionBitEncoding (LedgerBits))

end SymPlGH.Record
