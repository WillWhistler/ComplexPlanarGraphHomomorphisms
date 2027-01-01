module

public import SymPlGH.Problem.Projected.ProjectedHostArchiveRead
public import SymPlGH.Problem.Projected.ProjectedHostCornerReopening

/-!
# Read the named corner and the full siblings from its owner

The original owner number selects its resolved placed tape.
Each sibling window is read from that same tape; the unary
steps keep their whole registered strips by address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_projectedArchiveCornerWindows := natBitEncoding
abbrev B_projectedArchiveCornerWindows := boolBitEncoding
abbrev ProjectedArchiveCornerWindows.Mark := liveHostProjectorMarkBits
open ProjectedArchiveCornerWindows
abbrev ProjectedArchiveCornerWindows.Tape := listBitEncoding projectedHostTokenBits
abbrev ProjectedArchiveCornerWindows.Tapes := listBitEncoding Tape
abbrev Rows_projectedArchiveCornerWindows := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev Query_projectedArchiveCornerWindows := prodBitEncoding N_projectedArchiveCornerWindows Mark
abbrev ProjectedArchiveCornerWindows.Archive := prodBitEncoding Rows_projectedArchiveCornerWindows Query_projectedArchiveCornerWindows
abbrev W_projectedArchiveCornerWindows := projectedHostWindowBits
abbrev F_projectedArchiveCornerWindows := projectedHostPositionedStepBits
abbrev ProjectedArchiveCornerWindows.Frames := listBitEncoding F_projectedArchiveCornerWindows
abbrev ProjectedArchiveCornerWindows.Read := projectedHostCornerReadBits
abbrev ProjectedArchiveCornerWindows.Sibling := prodBitEncoding B_projectedArchiveCornerWindows W_projectedArchiveCornerWindows
abbrev Payload_projectedArchiveCornerWindows := sumBitEncoding N_projectedArchiveCornerWindows Sibling

def siblingTapeProgram :
    Program (List ProjectedHostToken × ProjectedHostPositionedStep) (List (List ProjectedHostToken))
      (prodBitEncoding Tape F_projectedArchiveCornerWindows) Tapes := by
  let input := prodBitEncoding Tape F_projectedArchiveCornerWindows
  let tape := projectFirst Tape F_projectedArchiveCornerWindows
  let frame := (projectSecond N_projectedArchiveCornerWindows Payload_projectedArchiveCornerWindows).comp (projectSecond Tape F_projectedArchiveCornerWindows)
  let hasSibling := (twoWaySumProgram (constant N_projectedArchiveCornerWindows B_projectedArchiveCornerWindows false) (constant Sibling B_projectedArchiveCornerWindows true)).comp frame
  let window := (twoWaySumProgram (constant N_projectedArchiveCornerWindows W_projectedArchiveCornerWindows (0,0)) (projectSecond B_projectedArchiveCornerWindows W_projectedArchiveCornerWindows)).comp frame
  let one := (singletonFramedList Tape).comp (projectedHostWindowProgram.comp (window.fanout tape))
  exact (selectByBool Tapes).comp (hasSibling.fanout (one.fanout (constant input Tapes [])))

/-- Copy each whole product sibling in path order, leaving the
separate strip addresses in the path read. -/
def projectedHostSiblingWindowsProgram :
    Program (List ProjectedHostToken × List ProjectedHostPositionedStep) (List (List ProjectedHostToken))
      (prodBitEncoding Tape Frames) Tapes :=
  (flattenFramedList Tape).comp (retainedWordRow siblingTapeProgram)

/-- A read of a projected archive corner: the corner read and the full sibling tapes. -/
abbrev ProjectedArchiveCornerRead := ProjectedHostCornerRead × List (List ProjectedHostToken)

abbrev ProjectedArchiveCornerWindows.Opened := prodBitEncoding Read Tapes
abbrev ProjectedArchiveCornerWindows.Result := optionBitEncoding Opened

/-- Read the original owner and chosen corner, including the
whole sibling tapes at that owner's actual saved positions. -/
def projectedHostArchiveCornerReopenProgram :
    Program (List (List ProjectedHostLocalInstruction) × (ℕ × LiveHostProjectorMark))
      (Option ProjectedArchiveCornerRead) Archive Result := by
  let query := projectSecond Rows_projectedArchiveCornerWindows Query_projectedArchiveCornerWindows
  let owner := (projectFirst N_projectedArchiveCornerWindows Mark).comp query
  let mark := (projectSecond N_projectedArchiveCornerWindows Mark).comp query
  let all := projectedHostPostordersProgram.comp (projectFirst Rows_projectedArchiveCornerWindows Query_projectedArchiveCornerWindows)
  let tape := (selectFramedListGetD Tape []).comp (owner.fanout all)
  let answer := projectedHostCornerReopenProgram.comp (mark.fanout tape)
  let found := (optionIsSome Read).comp answer
  let read := (optionGetD Read ((0,0),[])).comp answer
  let steps := (projectSecond W_projectedArchiveCornerWindows Frames).comp read
  let siblings := projectedHostSiblingWindowsProgram.comp (tape.fanout steps)
  let output := (optionSome Opened).comp (read.fanout siblings)
  exact (selectByBool Result).comp (found.fanout (output.fanout (constant Archive Result none)))

end SymPlGH.Record
