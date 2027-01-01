module

public import SymPlGH.Problem.Chronological.ChronologicalBigonCut
public import SymPlGH.Problem.Fielded.FieldedCheckerboardBlackBigon

/-!
# The two original root exits of a numbered black bigon

The host's corners are the selected flag and its paired face
successor. Their next vertex flags survive the cut and name the
two roots receiving the grouped fringes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

namespace FieldedCheckerboardCutRead

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

end FieldedCheckerboardCutRead

abbrev N_chronologicalBlackBigonPorts := natBitEncoding
abbrev ChronologicalBlackBigonPorts.Names := listBitEncoding N_chronologicalBlackBigonPorts
open ChronologicalBlackBigonPorts
abbrev Cut_chronologicalBlackBigonPorts := numericDegreeTwoUpdateBits
abbrev State_chronologicalBlackBigonPorts := numericCheckerboardScheduleStateBits
abbrev ChronologicalBlackBigonPorts.Start := prodBitEncoding State_chronologicalBlackBigonPorts physicalCornerTurnRowsBits
abbrev Choice_chronologicalBlackBigonPorts := optionBitEncoding numericCheckerboardPhysicalMoveBits
abbrev ChronologicalBlackBigonPorts.End := prodBitEncoding Choice_chronologicalBlackBigonPorts State_chronologicalBlackBigonPorts

/-- The bit encoding of `(ℕ × ℕ) × (ℕ × ℕ)`. -/
abbrev blackBigonSlotsBits : BitEncoding ((ℕ × ℕ) × (ℕ × ℕ)) :=
  prodBitEncoding (prodBitEncoding N_chronologicalBlackBigonPorts N_chronologicalBlackBigonPorts) (prodBitEncoding N_chronologicalBlackBigonPorts N_chronologicalBlackBigonPorts)

/-- Read the two host flags and the two original root exits
from the same old core row. -/
def blackBigonStepSlotsProgram : Program FieldedCheckerboardStep ((ℕ × ℕ) × (ℕ × ℕ))
    fieldedCheckerboardStepBits blackBigonSlotsBits := by
  let old := (projectFirst State_chronologicalBlackBigonPorts physicalCornerTurnRowsBits).comp (projectFirst Start End)
  let core := (projectFirst Cut_chronologicalBlackBigonPorts (listBitEncoding numericCheckerboardEditBits)).comp old
  let names := (projectFirst Names (prodBitEncoding numericCheckerboardMapBits N_chronologicalBlackBigonPorts)).comp core
  let map := (projectFirst numericCheckerboardMapBits N_chronologicalBlackBigonPorts).comp
    ((projectSecond Names (prodBitEncoding numericCheckerboardMapBits N_chronologicalBlackBigonPorts)).comp core)
  let rot := (projectFirst Names Names).comp map
  let faces := (projectFirst Names Names).comp (numericCheckerboardDualProgram.comp map)
  let getMove := (optionGetD numericCheckerboardPhysicalMoveBits (0,0,0)).comp
    ((projectFirst Choice_chronologicalBlackBigonPorts State_chronologicalBlackBigonPorts).comp (projectSecond Start End))
  let displayed := (projectFirst N_chronologicalBlackBigonPorts N_chronologicalBlackBigonPorts).comp ((projectSecond (finBitEncoding 5) (prodBitEncoding N_chronologicalBlackBigonPorts N_chronologicalBlackBigonPorts)).comp getMove)
  let lookup := selectFramedListGetD N_chronologicalBlackBigonPorts 0
  let other := lookup.comp (displayed.fanout faces)
  let name (dart : Program FieldedCheckerboardStep ℕ fieldedCheckerboardStepBits N_chronologicalBlackBigonPorts) :=
    lookup.comp (dart.fanout names)
  let exit (dart : Program FieldedCheckerboardStep ℕ fieldedCheckerboardStepBits N_chronologicalBlackBigonPorts) :=
    name (lookup.comp (dart.fanout rot))
  exact ((name displayed).fanout (name other)).fanout ((exit displayed).fanout (exit other))

end SymPlGH.Record
