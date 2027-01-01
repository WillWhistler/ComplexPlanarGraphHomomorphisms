module

public import SymPlGH.Problem.BlackBigon.BlackBigonMixedFanField
public import SymPlGH.Problem.BlackBigon.BlackBigonSeamFanReplay
public import SymPlGH.Problem.PhysicalCopyFanCorrection

/-!
# Charge each numbered black fan arm for its placed operation

The selected seam fixes the original root contour. Decoder bends
contribute their reverse scale and live marks their mate scale.
The corrected field product reads the same two occupied seam
coordinates as the groups on the two sides of the cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.CopyPartition
open SymPlGH.TwoSorted Matrix

abbrev N_blackBigonMixedFanLedger := natBitEncoding
abbrev BlackBigonMixedFanLedger.Step := fieldedCheckerboardStepBits
open BlackBigonMixedFanLedger
abbrev BlackBigonMixedFanLedger.Clock := prodBitEncoding Step (prodBitEncoding rootRosterBits N_blackBigonMixedFanLedger)
abbrev BlackBigonMixedFanLedger.Receipt := blackBigonStripReceiptBits
abbrev BlackBigonMixedFanLedger.Request := prodBitEncoding Clock Receipt

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k
/-- The unit-payment rows. -/
abbrev UnitsRow (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding (scalarLedgerBits G k) (prodBitEncoding (scalarLedgerBits G k) (scalarLedgerBits G k))
local notation "Payments" => UnitsRow G k
abbrev BlackBigonMixedFanLedger.Visits := listBitEncoding physicalRootPortBits

/-- One decision frame and one counted correction for the same
printed receipt. The two exponent counts come from its actual arms. -/
def blackBigonSeamMixedFanLedgerProgram :
    Program (((FieldedCheckerboardStep × (RootRoster × ℕ)) × BlackBigonStripReceipt) × (E × (E × E)))
      (List DecoratedRootSlot × E) (prodBitEncoding Request Payments) (prodBitEncoding Visits Ledger) := by
  let command := projectFirst Request Payments
  let clock := (projectFirst Clock Receipt).comp command
  let receipt := (projectSecond Clock Receipt).comp command
  let seam := prodBitEncoding (listBitEncoding N_blackBigonMixedFanLedger) (prodBitEncoding N_blackBigonMixedFanLedger (prodBitEncoding N_blackBigonMixedFanLedger N_blackBigonMixedFanLedger))
  let mark := (projectFirst liveHostProjectorMarkBits seam).comp receipt
  let step := (projectFirst Step (prodBitEncoding rootRosterBits N_blackBigonMixedFanLedger)).comp clock
  let roots := (projectSecond Step (prodBitEncoding rootRosterBits N_blackBigonMixedFanLedger)).comp clock
  let fan := (mark.fanout ((projectFirst rootRosterBits N_blackBigonMixedFanLedger).comp roots)).fanout
    (step.fanout ((projectSecond rootRosterBits N_blackBigonMixedFanLedger).comp roots))
  let count := lengthFramedList N_blackBigonMixedFanLedger
  let decoder := count.comp (blackBigonOneStripDecoderFanProgram.comp fan)
  let corner := count.comp (blackBigonOneStripCornerFanProgram.comp fan)
  let payment := projectSecond Request Payments
  let coefficient := (projectFirst Ledger (prodBitEncoding Ledger Ledger)).comp payment
  let scales := (projectSecond Ledger (prodBitEncoding Ledger Ledger)).comp payment
  let first := (projectFirst Ledger Ledger).comp scales
  let second := (projectSecond Ledger Ledger).comp scales
  let bends := degreeTwoLedgerCorrectionProgram.comp ((coefficient.fanout first).fanout decoder)
  let adjusted := degreeTwoLedgerCorrectionProgram.comp ((bends.fanout second).fanout corner)
  exact (blackBigonOneStripFanProgram.comp fan).fanout adjusted

attribute [local irreducible] blackBigonOneStripFanProgram blackBigonOneStripDecoderFanProgram
  blackBigonOneStripCornerFanProgram degreeTwoLedgerCorrectionProgram

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {word : Fin n → Bool} {currents : Fin n → R.PortCurrent}
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {A : NativePacketCut R embed word currents X}

attribute [local irreducible] blackBigonSeamMixedFanLedgerProgram

end SymPlGH.Record
