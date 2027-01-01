module

public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenBaseFan
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanPayments

/-!
# Retain the measured base fan's field ledger

The tag-two successor carries its chronological clock and the two
control receipt. The ledger prices the second stack using that clock,
the original signed tape and the same opened registry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E

abbrev N_blackLeafBaseFanLedger := natBitEncoding
abbrev Names_blackLeafBaseFanLedger := listBitEncoding N_blackLeafBaseFanLedger
abbrev BlackLeafBaseFanLedger.Visits := listBitEncoding (prodBitEncoding N_blackLeafBaseFanLedger N_blackLeafBaseFanLedger)
open BlackLeafBaseFanLedger
abbrev Mark_blackLeafBaseFanLedger := liveHostProjectorMarkBits
abbrev BlackLeafBaseFanLedger.Step := fieldedCheckerboardStepBits
abbrev Roots_blackLeafBaseFanLedger := rootRosterBits
abbrev BlackLeafBaseFanLedger.Clock := prodBitEncoding Step (prodBitEncoding Roots_blackLeafBaseFanLedger N_blackLeafBaseFanLedger)
abbrev BlackLeafBaseFanLedger.Thread := blackBigonStackFanThreadBits
abbrev BlackLeafBaseFanLedger.Outer := blackBigonStackFanOuterStateBits
abbrev BlackLeafBaseFanLedger.Graft := blackLeafFrozenGraftOutputBits
abbrev BlackLeafBaseFanLedger.Paid := blackLeafStackRuntimeOutputBits
private abbrev Frame := blackLeafFrozenBaseFanInputBits
abbrev BlackLeafBaseFanLedger.Out := blackLeafFrozenBaseFanOutputBits

/-- The frozen base fan output with its field ledger. -/
abbrev BlackLeafBaseFanLedgerOutput (G : Type) [CommGroup G] (k : ℕ) :=
  BlackLeafFrozenBaseFanOutput × List (Option (BlackBigonStackPaidFan G k))

/-- The bit encoding of `BlackLeafBaseFanLedgerOutput G k`. -/
abbrev blackLeafBaseFanLedgerOutputBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (BlackLeafBaseFanLedgerOutput G k) :=
  prodBitEncoding Out (listBitEncoding (optionBitEncoding (blackBigonStackPaidFanBits G k)))

/-- Price only the surviving base's printed visits. The detached
first stack already belongs to the tip coupon. -/
def blackLeafBaseFanPriceRowsProgram (leftUnit rightUnit : E) (menu : List Factors) (turn : E →* E) :
    Program (BlackLeafFrozenBaseFanOutput × AddressedWord)
      (List (Option (BlackBigonStackPaidFan G k))) (prodBitEncoding Out addressedWordBits)
      (listBitEncoding (optionBitEncoding (blackBigonStackPaidFanBits G k))) := by
  let output := projectFirst Out addressedWordBits
  let word := projectSecond Out addressedWordBits
  let rows := (nativePassageLedgerProgram leftUnit rightUnit menu).comp word
  let after := (projectSecond unaryNatBitEncoding Outer).comp
    ((projectSecond Graft (prodBitEncoding unaryNatBitEncoding Outer)).comp output)
  let clock := (projectFirst Clock (optionBitEncoding blackBigonStackFanCarryBits)).comp
    ((projectFirst Thread decoderStripPathsBits).comp after)
  let mark := (projectSecond Mark_blackLeafBaseFanLedger Mark_blackLeafBaseFanLedger).comp (blackBigonProjectedMarksProgram.comp
    ((projectFirst Step (prodBitEncoding Roots_blackLeafBaseFanLedger N_blackLeafBaseFanLedger)).comp clock))
  let graft := (projectFirst Graft (prodBitEncoding unaryNatBitEncoding Outer)).comp output
  let paid := (projectFirst Paid (prodBitEncoding Roots_blackLeafBaseFanLedger blackLeafResolvedFreezeOutputBits)).comp graft
  let prepared := (projectFirst blackBigonStackRetainedOutputBits blackLeafNumberedTipBits).comp paid
  let receipt := (projectFirst blackBigonStackReplayOutputBits blackBigonStackRetainedArcBits).comp prepared
  let visits := (projectSecond blackBigonProjectedReplayOutputBits
      (prodBitEncoding Names_blackLeafBaseFanLedger (prodBitEncoding Visits Visits))).comp receipt
  let registry := (projectFirst Names_blackLeafBaseFanLedger (prodBitEncoding Visits Visits)).comp visits
  let base := (projectSecond Visits Visits).comp ((projectSecond Names_blackLeafBaseFanLedger (prodBitEncoding Visits Visits)).comp visits)
  exact (blackBigonStackPaidFansProgram turn).comp ((clock.fanout ((mark.fanout registry).fanout rows)).fanout base)

attribute [local irreducible] blackBigonStackPaidFansProgram blackBigonProjectedMarksProgram nativePassageLedgerProgram

attribute [local irreducible] blackLeafFrozenBaseFanProgram

end SymPlGH.Record
