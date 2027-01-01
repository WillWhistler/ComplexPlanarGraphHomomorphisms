module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackReplay
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanPayments
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Attach the per-visit corrections to the two printed black cuts

The first fan list reads the registry just after opening the first
control. The second reads the registry produced from that host.
Both lists read the initial signed word tape at their original handles.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonStackPaidReplay := natBitEncoding
abbrev Names_blackBigonStackPaidReplay := listBitEncoding N_blackBigonStackPaidReplay
abbrev BlackBigonStackPaidReplay.Step := fieldedCheckerboardStepBits
open BlackBigonStackPaidReplay
private abbrev stackPaidTape := listBitEncoding projectedHostTokenBits
abbrev Mark_blackBigonStackPaidReplay := liveHostProjectorMarkBits
abbrev BlackBigonStackPaidReplay.Visits := listBitEncoding (prodBitEncoding N_blackBigonStackPaidReplay N_blackBigonStackPaidReplay)
abbrev BlackBigonStackPaidReplay.Clock := prodBitEncoding Step (prodBitEncoding rootRosterBits N_blackBigonStackPaidReplay)
abbrev Group_blackBigonStackPaidReplay := blackBigonProjectedReplayOutputBits
abbrev Raw_blackBigonStackPaidReplay := blackBigonStackReplayOutputBits
private abbrev Input := blackBigonProjectedReplayInputBits
abbrev BlackBigonStackPaidReplay.Carry := prodBitEncoding rootRosterBits N_blackBigonStackPaidReplay

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
abbrev Layers (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  listBitEncoding (optionBitEncoding (blackBigonStackPaidFanBits G k))

/-- The optional paid fans of the visits. -/
abbrev BlackBigonStackFanLedgers (G : Type) [CommGroup G] (k : ℕ) :=
  List (Option (BlackBigonStackPaidFan G k)) × List (Option (BlackBigonStackPaidFan G k))

/-- The bit encoding of fan ledgers. -/
abbrev blackBigonStackFanLedgersBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding (Layers G k) (Layers G k)

abbrev BlackBigonStackPaidReplay.OldWords := prodBitEncoding addressedWordBits Names_blackBigonStackPaidReplay
abbrev LedgerFrame := prodBitEncoding Clock OldWords

/-- The input of the fan ledger program. -/
abbrev BlackBigonStackFanLedgerInput := ((FieldedCheckerboardStep × (RootRoster × ℕ)) × (AddressedWord × List ℕ)) ×
  BlackBigonStackReplayOutput

/-- The bit encoding of `BlackBigonStackFanLedgerInput`, as pairs of `LedgerFrame` and `Raw`. -/
abbrev blackBigonStackFanLedgerInputBits : BitEncoding BlackBigonStackFanLedgerInput := prodBitEncoding LedgerFrame Raw_blackBigonStackPaidReplay

/-- Both corrections read the original words at the visits of the
supplied replay receipt. The first list uses its exact registry prefix. -/
def blackBigonStackFanLedgerProgram (leftUnit rightUnit : E) (menu : List (NativePassageFactors E)) (turn : E →* E) :
    Program BlackBigonStackFanLedgerInput (BlackBigonStackFanLedgers G k)
      blackBigonStackFanLedgerInputBits (blackBigonStackFanLedgersBits G k) := by
  let frame := projectFirst LedgerFrame Raw_blackBigonStackPaidReplay
  let clock := (projectFirst Clock OldWords).comp frame
  let step := (projectFirst Step Carry).comp clock
  let old := (projectSecond Clock OldWords).comp frame
  let words := (projectFirst addressedWordBits Names_blackBigonStackPaidReplay).comp old
  let registry := (projectSecond addressedWordBits Names_blackBigonStackPaidReplay).comp old
  let marks := blackBigonProjectedMarksProgram.comp step
  let opened := projectSecond LedgerFrame Raw_blackBigonStackPaidReplay
  let controls := prodBitEncoding Visits Visits
  let recorded := (projectSecond Group_blackBigonStackPaidReplay (prodBitEncoding Names_blackBigonStackPaidReplay controls)).comp opened
  let finalRegistry := (projectFirst Names_blackBigonStackPaidReplay controls).comp recorded
  let visits := (projectSecond Names_blackBigonStackPaidReplay controls).comp recorded
  let leftVisits := (projectFirst Visits Visits).comp visits
  let rightVisits := (projectSecond Visits Visits).comp visits
  let count := (lengthFramedList (prodBitEncoding N_blackBigonStackPaidReplay N_blackBigonStackPaidReplay)).comp leftVisits
  let firstEnd := add.comp (((lengthFramedList N_blackBigonStackPaidReplay).comp registry).fanout (add.comp (count.fanout count)))
  let firstRegistry := (takeFramedList N_blackBigonStackPaidReplay).comp (firstEnd.fanout finalRegistry)
  let rows := (nativePassageLedgerProgram leftUnit rightUnit menu).comp words
  let priced := blackBigonStackPaidFansProgram turn
  let left := priced.comp ((clock.fanout (((projectFirst Mark_blackBigonStackPaidReplay Mark_blackBigonStackPaidReplay).comp marks).fanout firstRegistry |>.fanout
      rows)).fanout leftVisits)
  let right := priced.comp ((clock.fanout (((projectSecond Mark_blackBigonStackPaidReplay Mark_blackBigonStackPaidReplay).comp marks).fanout finalRegistry |>.fanout
      rows)).fanout rightVisits)
  exact left.fanout right

attribute [local irreducible] blackBigonProjectedMarksProgram nativePassageLedgerProgram blackBigonStackPaidFansProgram

private abbrev Tables := prodBitEncoding groupedWordStateBits (prodBitEncoding Names_blackBigonStackPaidReplay Names_blackBigonStackPaidReplay)
private abbrev Host := prodBitEncoding Step stackPaidTape
private abbrev Request := prodBitEncoding Input Carry

attribute [local irreducible] blackBigonStackFanLedgerProgram

attribute [local irreducible] blackBigonStackReplayProgram

end SymPlGH.Record
