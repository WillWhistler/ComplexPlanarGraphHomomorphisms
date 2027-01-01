module

public import SymPlGH.Problem.BlackBigon.BlackBigonLeftBasedHost
public import SymPlGH.Problem.Projected.ProjectedHostInverseFace
public import SymPlGH.Problem.Projected.ProjectedArchiveCornerWindows
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow

/-!
# Read both original controls from the selected black-bigon row

The two-dart face fixes the labels in the resolved projected row.
Opening either original name retains the exact paid unary steps
and the complete sibling intervals in the same postorder.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Complexity.Structured Equiv.Perm

abbrev N_blackBigonProjectedMarks := natBitEncoding
abbrev B_blackBigonProjectedMarks := boolBitEncoding
abbrev BlackBigonProjectedMarks.Step := fieldedCheckerboardStepBits
open BlackBigonProjectedMarks
abbrev BlackBigonProjectedMarks.Mark := liveHostProjectorMarkBits
abbrev Tape := listBitEncoding projectedHostTokenBits
private abbrev Tapes := listBitEncoding Tape
abbrev Pair_blackBigonProjectedMarks := prodBitEncoding N_blackBigonProjectedMarks N_blackBigonProjectedMarks

def originalMarkProgram : Program ℕ LiveHostProjectorMark N_blackBigonProjectedMarks Mark :=
  ((ofFiniteDomain B_blackBigonProjectedMarks B_blackBigonProjectedMarks Bool.not).comp parity).fanout (Program.identity N_blackBigonProjectedMarks)

/-- The same flags used by the numbered black-bigon writer. -/
def blackBigonProjectedMarksProgram : Program FieldedCheckerboardStep
    (LiveHostProjectorMark × LiveHostProjectorMark) Step (prodBitEncoding Mark Mark) :=
  let flags := (projectFirst Pair_blackBigonProjectedMarks Pair_blackBigonProjectedMarks).comp blackBigonStepSlotsProgram
  (originalMarkProgram.comp ((projectFirst N_blackBigonProjectedMarks N_blackBigonProjectedMarks).comp flags)).fanout
    (originalMarkProgram.comp ((projectSecond N_blackBigonProjectedMarks N_blackBigonProjectedMarks).comp flags))

private abbrev Opened := prodBitEncoding projectedHostCornerReadBits Tapes
private abbrev Optional := optionBitEncoding Opened
abbrev AtCorner := prodBitEncoding Mark Tape


end SymPlGH.Record
