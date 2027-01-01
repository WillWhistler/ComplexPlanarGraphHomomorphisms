module

public import SymPlGH.Problem.Fielded.FieldedChronologicalWhiteBigonContact
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Read both surviving host rows in their original slot numbering

The clock chooses its old white face. Its current host contours
are read through the same original-address directory.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured

abbrev N_whiteBigonOriginalHostClockProgram := natBitEncoding
abbrev WhiteBigonOriginalHostClockProgram.Names := listBitEncoding N_whiteBigonOriginalHostClockProgram
open WhiteBigonOriginalHostClockProgram
abbrev Rows_whiteBigonOriginalHostClockProgram := prodBitEncoding Names Names
abbrev State_whiteBigonOriginalHostClockProgram := numericCheckerboardScheduleStateBits
abbrev WhiteBigonOriginalHostClockProgram.Start := prodBitEncoding State_whiteBigonOriginalHostClockProgram physicalCornerTurnRowsBits
abbrev WhiteBigonOriginalHostClockProgram.Move := numericCheckerboardPhysicalMoveBits
abbrev Close := prodBitEncoding (optionBitEncoding Move) State_whiteBigonOriginalHostClockProgram
abbrev WhiteBigonOriginalHostClockProgram.Step := fieldedCheckerboardStepBits

def originalWhiteBigonSlotProgram : Program (List ℕ × ℕ) ℕ (prodBitEncoding Names N_whiteBigonOriginalHostClockProgram) N_whiteBigonOriginalHostClockProgram :=
  (selectFramedListGetD N_whiteBigonOriginalHostClockProgram 0).comp (swapProduct Names N_whiteBigonOriginalHostClockProgram)

/-- Read the two actual old host tails and bind every retained slot
to the original flag at the same selected clock. -/
def whiteBigonOriginalHostRowsAtClockProgram : Program FieldedCheckerboardStep (List ℕ × List ℕ) Step Rows_whiteBigonOriginalHostClockProgram := by
  let old := (projectFirst State_whiteBigonOriginalHostClockProgram physicalCornerTurnRowsBits).comp (projectFirst Start Close)
  let update := (projectFirst numericDegreeTwoUpdateBits (listBitEncoding numericCheckerboardEditBits)).comp old
  let maps := prodBitEncoding numericCheckerboardMapBits N_whiteBigonOriginalHostClockProgram
  let names := (projectFirst Names maps).comp update
  let map := (projectFirst numericCheckerboardMapBits N_whiteBigonOriginalHostClockProgram).comp ((projectSecond Names maps).comp update)
  let chosen := (projectFirst (optionBitEncoding Move) State_whiteBigonOriginalHostClockProgram).comp (projectSecond Start Close)
  let address := (projectSecond (finBitEncoding 5) (prodBitEncoding N_whiteBigonOriginalHostClockProgram N_whiteBigonOriginalHostClockProgram)).comp
    ((optionGetD Move (0,0,0)).comp chosen)
  let dart := (projectFirst N_whiteBigonOriginalHostClockProgram N_whiteBigonOriginalHostClockProgram).comp address
  let slots := numericWhiteBigonHostSlotsProgram.comp (map.fanout dart)
  let read := retainedWordRow originalWhiteBigonSlotProgram
  exact (read.comp (names.fanout ((projectFirst Names Names).comp slots))).fanout
    (read.comp (names.fanout ((projectSecond Names Names).comp slots)))

namespace FieldedCheckerboardCutRead

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

end FieldedCheckerboardCutRead

end SymPlGH.Record
