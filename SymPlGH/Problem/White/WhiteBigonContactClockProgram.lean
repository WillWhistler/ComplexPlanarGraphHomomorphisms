module

public import SymPlGH.Problem.White.WhiteBigonDirectedBankScan

/-!
# Issue the original white-bigon requests at the printed clock

The contact's gate is read directly from the selected tag-three row.
The mate and direction rows choose the old forward edge address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_whiteBigonContactClockProgram := natBitEncoding
abbrev WhiteBigonContactClockProgram.Names := listBitEncoding N_whiteBigonContactClockProgram
open WhiteBigonContactClockProgram
abbrev WhiteBigonContactClockProgram.Flags := listBitEncoding boolBitEncoding
abbrev Gate_whiteBigonContactClockProgram := prodBitEncoding N_whiteBigonContactClockProgram N_whiteBigonContactClockProgram
abbrev State_whiteBigonContactClockProgram := numericCheckerboardScheduleStateBits
abbrev WhiteBigonContactClockProgram.Start := prodBitEncoding State_whiteBigonContactClockProgram physicalCornerTurnRowsBits
abbrev WhiteBigonContactClockProgram.Move := numericCheckerboardPhysicalMoveBits
abbrev WhiteBigonContactClockProgram.End := prodBitEncoding (optionBitEncoding Move) State_whiteBigonContactClockProgram
abbrev WhiteBigonContactClockProgram.Step := fieldedCheckerboardStepBits

/-- Read the original chosen gate of the white-bigon branch. -/
def whiteBigonClockGateProgram : Program FieldedCheckerboardStep SweptWireAddress Step Gate_whiteBigonContactClockProgram := by
  let selected := (projectFirst (optionBitEncoding Move) State_whiteBigonContactClockProgram).comp (projectSecond Start End)
  let move := (optionGetD Move (0,0,0)).comp selected
  let names := (projectSecond (finBitEncoding 5) Gate_whiteBigonContactClockProgram).comp move
  let prior := (projectSecond N_whiteBigonContactClockProgram N_whiteBigonContactClockProgram).comp names
  exact prior.fanout (constant Step N_whiteBigonContactClockProgram 3)

/-- The original banks of a white bigon: the flags and the two bank rows. -/
abbrev WhiteBigonOriginalBanks := List Bool × (List ℕ × List ℕ)

/-- The bit encoding of `WhiteBigonOriginalBanks`. -/
abbrev whiteBigonOriginalBanksBits : BitEncoding WhiteBigonOriginalBanks :=
  prodBitEncoding Flags (prodBitEncoding Names Names)

abbrev WhiteBigonContactClockProgram.In := prodBitEncoding Step (prodBitEncoding Names whiteBigonOriginalBanksBits)

/-- Compute the contact requests directly from the selected clock
and both original bank rosters. -/
def whiteBigonContactsAtClockProgram :
    Program (FieldedCheckerboardStep × List ℕ × WhiteBigonOriginalBanks) (List NumericSweptContact)
      In (listBitEncoding numericSweptContactBits) := by
  let clock := projectFirst Step (prodBitEncoding Names whiteBigonOriginalBanksBits)
  let source := projectSecond Step (prodBitEncoding Names whiteBigonOriginalBanksBits)
  let mates := (projectFirst Names whiteBigonOriginalBanksBits).comp source
  let banks := (projectSecond Names whiteBigonOriginalBanksBits).comp source
  let flags := (projectFirst Flags (prodBitEncoding Names Names)).comp banks
  let shores := (projectSecond Flags (prodBitEncoding Names Names)).comp banks
  let right := (projectFirst Names Names).comp shores
  let left := (projectSecond Names Names).comp shores
  let gate := whiteBigonClockGateProgram.comp clock
  exact whiteBigonDirectedBankScanProgram.comp (mates.fanout ((flags.fanout (right.fanout gate)).fanout left))

namespace FieldedCheckerboardCutRead

open SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization unitInterval

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

end FieldedCheckerboardCutRead

end SymPlGH.Record
