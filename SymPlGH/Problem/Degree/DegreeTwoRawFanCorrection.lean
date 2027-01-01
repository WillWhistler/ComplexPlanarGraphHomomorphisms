module

public import SymPlGH.Problem.Degree.DegreeTwoFanCorrectionProduct
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayWordTape
public import SymPlGH.Problem.White.WhiteBigonWholeBankPayment

/-!
# Pay the original reverse at each issued endpoint visit
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k
local notation "Cost" => optionBitEncoding Ledger
local notation "Factors" => NativePassageFactors E
local notation "Rows" => listBitEncoding (nativePassageFactorsBits G k)
local notation "Paid" => BlackBigonStackPaidFan G k
local notation "PaidBits" => blackBigonStackPaidFanBits G k
local notation "PaidOption" => optionBitEncoding PaidBits
local notation "Prices" => blackBigonStackFanLedgersBits G k

local notation "VisitInput" => prodBitEncoding PaidBits Rows

def degreeTwoIssuedFanUnitProductProgram
    (pay : Program (Paid × List Factors) (Option E) VisitInput Cost) :
    Program (BlackBigonStackFanLedgers G k × List Factors) (Option E) (prodBitEncoding Prices Rows) Cost := by
  let defaultVisit : Paid := (blackBigonStackReceipt (false,0) [] (0,0),[],1)
  let oneVisit := (bindOptionWithRetained pay defaultVisit).comp (swapProduct Rows PaidOption)
  let entries := (appendFramedList PaidOption).comp (projectFirst Prices Rows)
  exact terminalLedgerProductProgram.comp
    ((retainedWordRow oneVisit).comp ((projectSecond Prices Rows).fanout entries))

/-- Follow the source address of each printed visit into the entering
ledger tape and read its old reverse unit. -/
def degreeTwoFanReverseProductProgram (turn : E →* E) :
    Program (BlackBigonStackFanLedgers G k × List Factors) (Option E)
      (prodBitEncoding Prices Rows) Cost := by
  let names := prodBitEncoding (listBitEncoding physicalRootPortBits) Ledger
  let source := (projectFirst blackBigonStripReceiptBits names).comp (projectFirst PaidBits Rows)
  let read := (mapOptionProgram (projectFirst Ledger Ledger) (1,1)).comp
    ((blackBigonSeamFanTapePaymentsProgram turn).comp (source.fanout (projectSecond PaidBits Rows)))
  exact degreeTwoIssuedFanUnitProductProgram read

attribute [local irreducible] blackBigonSeamFanTapePaymentsProgram terminalLedgerProductProgram in

attribute [local irreducible] degreeTwoFanReverseProductProgram degreeTwoFanCorrectionProductProgram in

/-- The bit encoding of a fielded checkerboard step. -/
abbrev degreeTwoRawFanCorrectionStep := fieldedCheckerboardStepBits
private abbrev Replay := prodBitEncoding degreeTwoPaidWrappedReplayOutputBits
  (prodBitEncoding rootRosterBits checkerboardReplayWordsBits)
local notation "State" => checkerboardReplayStateBits G k
local notation "Input" => prodBitEncoding State degreeTwoRawFanCorrectionStep

local notation "VisitProduct" =>
  Program (BlackBigonStackFanLedgers G k × List Factors) (Option E) (prodBitEncoding Prices Rows) Cost

section OriginalHost

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

variable {q period phasePeriod n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {V : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers V period phasePeriod}
  {L : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}

open SymPlGH.TwoSorted.NativeFringeEntry

end OriginalHost

end SymPlGH.Record
