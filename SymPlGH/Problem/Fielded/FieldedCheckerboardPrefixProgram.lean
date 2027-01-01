module

public import SymPlGH.Problem.Checkerboard.CheckerboardCornerTurnProgram
public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleProgram

/-!
# Read the actual marked checkerboard prefix and corner rows

The prefix makes the same original moves as the full schedule.
Both corner successors and the current map use this prefix's
original dart crosswalk.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- The bit encoding of `FieldedEvenEdgefulInput R × List Unit`. -/
abbrev fieldedCheckerboardClockBits : BitEncoding (FieldedEvenEdgefulInput R × List Unit) :=
  prodBitEncoding (fieldedEvenEdgefulInputBits R) (listBitEncoding unitBitEncoding)

/-- Compile the actual selected prefix from the original fielded
input and a physical tick word. -/
def fieldedEvenCheckerboardPrefixProgram :
    Program (FieldedEvenEdgefulInput R × List Unit) NumericCheckerboardScheduleState
      (fieldedCheckerboardClockBits R) numericCheckerboardScheduleStateBits := by
  let seed := (seededCheckerboardMapProgram.restrictInput (predicate := HasEvenCheckerboardLaw R)).comp
    (fieldedEvenCheckerboardSeedProgram R)
  exact numericCheckerboardScheduleWithClockProgram.comp (seed.mapFirst (listBitEncoding unitBitEncoding))

/-- The prefix program returns the checkerboard schedule prefix at the clock. -/
theorem fieldedEvenCheckerboardPrefixProgram_exact (input : FieldedEvenEdgefulInput R) (clock : List Unit)
    (fits : clock.length ≤ (publicBlockFaceMap input.val.val.graph).dartCount) :
    (fieldedEvenCheckerboardPrefixProgram R).run (input,clock) =
      fieldedEvenCheckerboardSchedulePrefix R input clock := by
  let map := publicBlockFaceMap input.val.val.graph
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  change numericCheckerboardScheduleWithClockProgram.run (seededCheckerboardMapProgram.run seeded,clock) = _
  rw [seededCheckerboardMapProgram_exact]
  change numericCheckerboardScheduleWithClockProgram.run ((map.checkerboardMoveRows,seeded.seed.val.val),clock) = _
  refine numericCheckerboardScheduleWithClockProgram_exact map.checkerboardMoveRows seeded.seed.val.val
    (numericCheckerboardScheduleInputBound_mapCode map seeded.seed.val) clock ?_
  simpa only [numericSuccessorTable_length] using fits

/-- The compiled prefix presents both current and original numbers.
The corner rows use that same current state and its original map. -/
def fieldedEvenCheckerboardPrefixCornerProgram : Program (FieldedEvenEdgefulInput R × List Unit)
    (NumericCheckerboardScheduleState × List PhysicalCornerTurnRow)
    (fieldedCheckerboardClockBits R) (prodBitEncoding numericCheckerboardScheduleStateBits physicalCornerTurnRowsBits) := by
  let sourceBits := fieldedEvenEdgefulInputBits R
  let clockBits := listBitEncoding unitBitEncoding
  let state := fieldedEvenCheckerboardPrefixProgram R
  let seeded := (seededCheckerboardMapProgram.restrictInput (predicate := HasEvenCheckerboardLaw R)).comp
    (fieldedEvenCheckerboardSeedProgram R)
  let original := (projectFirst checkerboardMapBits natBitEncoding).comp (seeded.comp (projectFirst sourceBits clockBits))
  let mapBits := numericCheckerboardMoveInputBits
  let historyBits := listBitEncoding numericCheckerboardEditBits
  let originBits := listBitEncoding natBitEncoding
  let view := (projectFirst numericDegreeTwoUpdateBits historyBits).comp state
  let current := (projectFirst checkerboardMapBits natBitEncoding).comp ((projectSecond originBits mapBits).comp view)
  let origins := (projectFirst originBits mapBits).comp view
  exact state.fanout (physicalCornerTurnProgram.comp ((original.fanout current).fanout origins))

/-- For a clock no longer than the dart count, the prefix corner program returns the schedule
    prefix state for that clock together with the physical corner turn of the checkerboard tables
    at that state. -/
theorem fieldedEvenCheckerboardPrefixCornerProgram_exact (input : FieldedEvenEdgefulInput R) (clock : List Unit)
    (fits : clock.length ≤ (publicBlockFaceMap input.val.val.graph).dartCount) :
    let map := publicBlockFaceMap input.val.val.graph
    let state := fieldedEvenCheckerboardSchedulePrefix R input clock
    (fieldedEvenCheckerboardPrefixCornerProgram R).run (input,clock) =
      (state,physicalCornerTurnProgram.run ((numericCheckerboardTables map,state.1.2.1),state.1.1)) := by
  let seen := (fieldedEvenCheckerboardPrefixProgram R).run (input,clock)
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  change (seen,physicalCornerTurnProgram.run (( (seededCheckerboardMapProgram.run seeded).1,seen.1.2.1),seen.1.1)) = _
  rw [seededCheckerboardMapProgram_exact]
  dsimp only [seen]
  rw [fieldedEvenCheckerboardPrefixProgram_exact R input clock fits]
  rfl

end SymPlGH.Record
