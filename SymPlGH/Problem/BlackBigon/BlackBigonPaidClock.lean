module

public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredClock
public import SymPlGH.Problem.BlackBigon.BlackBigonStackPaidReplay

/-!
# Carry both field correction lists through the measured black-bigon clock

The measured transition produces one pair of stacks. The
ledger writer reads its original addresses and the entering word tape.
The next-state writer and ledger use that same receipt.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E

abbrev N_blackBigonPaidClock := natBitEncoding
abbrev Names_blackBigonPaidClock := listBitEncoding N_blackBigonPaidClock
abbrev BlackBigonPaidClock.Step := fieldedCheckerboardStepBits
open BlackBigonPaidClock
abbrev Roots_blackBigonPaidClock := rootRosterBits
abbrev State_blackBigonPaidClock := boundHostStateBits
abbrev Rows_blackBigonPaidClock := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev BlackBigonPaidClock.Paths := prodBitEncoding decoderStripPathsBits decoderStripPathsBits
abbrev BlackBigonPaidClock.Layout := liveHostSlotDirectoryBits
abbrev Context_blackBigonPaidClock := prodBitEncoding (prodBitEncoding Rows_blackBigonPaidClock Rows_blackBigonPaidClock) (prodBitEncoding Layout Paths)
abbrev BlackBigonPaidClock.Before := prodBitEncoding Step (prodBitEncoding Roots_blackBigonPaidClock State_blackBigonPaidClock)
abbrev BlackBigonPaidClock.Mounted := prodBitEncoding groupedWordStateBits Names_blackBigonPaidClock
abbrev BlackBigonPaidClock.Enter := prodBitEncoding Mounted Before
abbrev BlackBigonPaidClock.Clock := blackBigonProjectedClockInputBits
abbrev Input_blackBigonPaidClock := blackBigonMeasuredClockInputBits
abbrev BlackBigonPaidClock.Answer := optionBitEncoding blackBigonStackFanRootOutputBits
abbrev Printed := prodBitEncoding blackBigonStackReplayOutputBits Answer

/-- The output of the paid clock: the measured clock output and the field corrections. -/
abbrev BlackBigonPaidClockOutput (G : Type) [CommGroup G] (k : ℕ) :=
  BlackBigonMeasuredClockOutput × BlackBigonStackFanLedgers G k

/-- The bit encoding of paid clock outputs. -/
abbrev blackBigonPaidClockOutputBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding Printed (blackBigonStackFanLedgersBits G k)

def clockLedgerMount (leftUnit rightUnit : E) (menu : List Factors) (turn : E →* E) :
    Program (BlackBigonMeasuredClockOutput × BlackBigonMeasuredClockInput) (BlackBigonStackFanLedgers G k)
      (prodBitEncoding Printed Input_blackBigonPaidClock) (blackBigonStackFanLedgersBits G k) := by
  let paid := projectFirst Printed Input_blackBigonPaidClock
  let receipt := (projectFirst blackBigonStackReplayOutputBits Answer).comp paid
  let input := (projectFirst Clock Names_blackBigonPaidClock).comp (projectSecond Printed Input_blackBigonPaidClock)
  let enter := (projectFirst Enter Context_blackBigonPaidClock).comp input
  let before := (projectSecond Mounted Before).comp enter
  let original := (projectFirst Mounted Before).comp enter
  let step := (projectFirst Step (prodBitEncoding Roots_blackBigonPaidClock State_blackBigonPaidClock)).comp before
  let tail := (projectSecond Step (prodBitEncoding Roots_blackBigonPaidClock State_blackBigonPaidClock)).comp before
  let roots := (projectFirst Roots_blackBigonPaidClock State_blackBigonPaidClock).comp tail
  let state := (projectSecond Roots_blackBigonPaidClock State_blackBigonPaidClock).comp tail
  let storage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp state
  let directory := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let fresh := (lengthFramedList N_blackBigonPaidClock).comp ((projectFirst Names_blackBigonPaidClock (listBitEncoding boolBitEncoding)).comp directory)
  let words := (projectFirst addressedWordBits N_blackBigonPaidClock).comp ((projectFirst groupedWordStateBits Names_blackBigonPaidClock).comp original)
  let registry := (projectSecond groupedWordStateBits Names_blackBigonPaidClock).comp original
  let clock := step.fanout (roots.fanout fresh)
  exact (blackBigonStackFanLedgerProgram leftUnit rightUnit menu turn).comp
      ((clock.fanout (words.fanout registry)).fanout receipt)

attribute [local irreducible] blackBigonMeasuredClockProgram blackBigonStackFanLedgerProgram

/-- Keep the one actual numbered successor with its two original
fan lists, priced on the old tape. -/
def blackBigonPaidClockProgram (leftUnit rightUnit : E) (menu : List Factors) (turn : E →* E) :
    Program BlackBigonMeasuredClockInput (Option (BlackBigonPaidClockOutput G k)) Input_blackBigonPaidClock
      (optionBitEncoding (blackBigonPaidClockOutputBits G k)) :=
  (mapOptionWithRetained (clockLedgerMount leftUnit rightUnit menu turn) (default,none)).comp
    (blackBigonMeasuredClockProgram.fanout (Program.identity Input_blackBigonPaidClock))

end SymPlGH.Record
