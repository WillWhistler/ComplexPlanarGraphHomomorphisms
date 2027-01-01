module

public import SymPlGH.Source.Numeric.NumericChordSwitchRoundProgram
public import SymPlGH.Source.Fixed.FixedPairingBoundedCurveRouting
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# One clock tick of printed curve routing

Keep the two mate views together with the number of successful
switches. The round's optional address is read from its retained
output. Only a present address increments the count.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericChordSwitchTickProgram.N := natBitEncoding
open NumericChordSwitchTickProgram
abbrev NumericChordSwitchTickProgram.U := unitBitEncoding
abbrev NumericChordSwitchTickProgram.Tables := numericChordSwitchTablesBits
abbrev RoundResult := numericChordSwitchScanOutputBits
abbrev NumericChordSwitchTickProgram.Choice := optionBitEncoding numericChordSwitchIndexBits

/-- The current tables together with the number of applied switches. -/
abbrev NumericChordRoutingState := NumericChordSwitchTables × ℕ

/-- The bit encoding of routing states: tables and a counter. -/
abbrev numericChordRoutingStateBits := prodBitEncoding Tables N
abbrev NumericChordSwitchTickProgram.State := numericChordRoutingStateBits
abbrev NumericChordSwitchTickProgram.TickInput := prodBitEncoding State U
abbrev NumericChordSwitchTickProgram.Response := prodBitEncoding RoundResult N

noncomputable def numericChordRoutingReadTickProgram :
    Program ((Option NumericChordSwitchIndex × NumericChordSwitchTables) × ℕ) NumericChordRoutingState
      Response State := by
  let response := projectFirst RoundResult N
  let oldCount := projectSecond RoundResult N
  let selected := (projectFirst Choice Tables).comp response
  let tables := (projectSecond Choice Tables).comp response
  let changed := (optionIsSome numericChordSwitchIndexBits).comp selected
  let nextCount := successor.comp oldCount
  exact tables.fanout ((selectByBool N).comp (changed.fanout (nextCount.fanout oldCount)))

/-- Execute one round, count any selected move, and retain the updated tables. -/
noncomputable def numericChordSwitchTickProgram :
    Program (NumericChordRoutingState × Unit) NumericChordRoutingState TickInput State := by
  let state := projectFirst State U
  let tables := (projectFirst Tables N).comp state
  let count := (projectSecond Tables N).comp state
  let round := numericChordSwitchRoundProgram.comp tables
  exact numericChordRoutingReadTickProgram.comp (round.fanout count)

/-- A tick runs one round and counts it when a switch is made. -/
@[simp] theorem numericChordSwitchTickProgram_run (tables : NumericChordSwitchTables) (count : ℕ) (tick : Unit) :
    numericChordSwitchTickProgram.run ((tables,count),tick) =
      let round := numericChordSwitchRoundProgram.run tables
      (round.2,if round.1.isSome then count + 1 else count) := by
  simp only [numericChordSwitchTickProgram,numericChordRoutingReadTickProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,optionIsSome_run,selectByBool_run,successor_run]

end SymPlGH.Source
