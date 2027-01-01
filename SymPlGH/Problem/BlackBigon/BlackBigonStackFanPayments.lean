module

public import SymPlGH.Problem.BlackBigon.BlackBigonSeamTapePayments
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackRegistry

/-!
# Compute the field correction for every printed stack visit

Each visit names the old word and both of its placed aliases.
All visits read one native payment tape and the actual root contour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open Matrix SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

abbrev N_blackBigonStackFanPayments := natBitEncoding
abbrev Names_blackBigonStackFanPayments := listBitEncoding N_blackBigonStackFanPayments
abbrev BlackBigonStackFanPayments.Step := fieldedCheckerboardStepBits
open BlackBigonStackFanPayments
abbrev BlackBigonStackFanPayments.Clock := prodBitEncoding Step (prodBitEncoding rootRosterBits N_blackBigonStackFanPayments)
abbrev Mark_blackBigonStackFanPayments := liveHostProjectorMarkBits
abbrev BlackBigonStackFanPayments.Visit := prodBitEncoding N_blackBigonStackFanPayments N_blackBigonStackFanPayments
abbrev BlackBigonStackFanPayments.Visits := listBitEncoding Visit
abbrev BlackBigonStackFanPayments.Receipt := blackBigonStripReceiptBits
abbrev BlackBigonStackFanPayments.Physical := listBitEncoding physicalRootPortBits

/-- Retain the two aliases beside the original address. -/
def blackBigonStackReceipt (mark : LiveHostProjectorMark) (registry : List ℕ) (visit : ℕ × ℕ) :
    BlackBigonStripReceipt :=
  (mark,registry,visit.1,visit.2,visit.2+1)

/-- The polynomial-time program sending `((mark,registry),visit)` to `blackBigonStackReceipt mark
    registry visit`. -/
def stackReceiptProgram : Program ((LiveHostProjectorMark × List ℕ) × (ℕ × ℕ)) BlackBigonStripReceipt
    (prodBitEncoding (prodBitEncoding Mark_blackBigonStackFanPayments Names_blackBigonStackFanPayments) Visit) Receipt := by
  let old := projectFirst (prodBitEncoding Mark_blackBigonStackFanPayments Names_blackBigonStackFanPayments) Visit
  let mark := (projectFirst Mark_blackBigonStackFanPayments Names_blackBigonStackFanPayments).comp old
  let registry := (projectSecond Mark_blackBigonStackFanPayments Names_blackBigonStackFanPayments).comp old
  let visit := projectSecond (prodBitEncoding Mark_blackBigonStackFanPayments Names_blackBigonStackFanPayments) Visit
  let source := (projectFirst N_blackBigonStackFanPayments N_blackBigonStackFanPayments).comp visit
  let first := (projectSecond N_blackBigonStackFanPayments N_blackBigonStackFanPayments).comp visit
  let second := successor.comp first
  exact mark.fanout (registry.fanout (source.fanout (first.fanout second)))

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k
local notation "Factors" => NativePassageFactors E
local notation "Rows" => listBitEncoding (nativePassageFactorsBits G k)

/-- A paid fan: a receipt, the root slots and the field corrections. -/
abbrev BlackBigonStackPaidFan (G : Type) [CommGroup G] (k : ℕ) :=
  BlackBigonStripReceipt × (List DecoratedRootSlot × ScalarLedger G k)

/-- The bit encoding of paid fans. -/
abbrev blackBigonStackPaidFanBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding Receipt (prodBitEncoding Physical (scalarLedgerBits G k))

local notation "Entrance" => prodBitEncoding Clock (prodBitEncoding (prodBitEncoding Mark_blackBigonStackFanPayments Names_blackBigonStackFanPayments) Rows)
local notation
    "Entr" => (FieldedCheckerboardStep × (RootRoster × ℕ)) × ((LiveHostProjectorMark × List ℕ) × List Factors)
local notation "Layer" => BlackBigonStackPaidFan G k
local notation "Result" => optionBitEncoding (blackBigonStackPaidFanBits G k)

/-- Use the ordinary counted fan correction on this exact numbered row. -/
def blackBigonStackPaidFanProgram (turn : E →* E) : Program (Entr × (ℕ × ℕ)) (Option Layer)
    (prodBitEncoding Entrance Visit) Result := by
  let input := prodBitEncoding Entrance Visit
  let common := projectFirst Entrance Visit
  let labels := prodBitEncoding Mark_blackBigonStackFanPayments Names_blackBigonStackFanPayments
  let clock := (projectFirst Clock (prodBitEncoding labels Rows)).comp common
  let data := (projectSecond Clock (prodBitEncoding labels Rows)).comp common
  let receipt := stackReceiptProgram.comp (((projectFirst labels Rows).comp data).fanout (projectSecond Entrance Visit))
  let payments := (blackBigonSeamFanTapePaymentsProgram turn).comp (receipt.fanout
      ((projectSecond labels Rows).comp data))
  let factors := prodBitEncoding Ledger Ledger
  let scales := (optionGetD factors (1,1)).comp payments
  let due := blackBigonSeamMixedFanLedgerProgram.comp ((clock.fanout receipt).fanout
      ((constant input Ledger 1).fanout scales))
  exact (selectByBool Result).comp (((optionIsSome factors).comp payments).fanout
    (((optionSome (blackBigonStackPaidFanBits G k)).comp (receipt.fanout due)).fanout (constant input Result none)))

attribute [local irreducible] blackBigonSeamFanTapePaymentsProgram blackBigonSeamMixedFanLedgerProgram

/-- Old words and roots are retained across the complete visit list. -/
def blackBigonStackPaidFansProgram (turn : E →* E) : Program (Entr × List (ℕ × ℕ)) (List (Option Layer))
    (prodBitEncoding Entrance Visits) (listBitEncoding Result) := retainedWordRow (blackBigonStackPaidFanProgram turn)

end SymPlGH.Record
