module

public import SymPlGH.Problem.Degree.DegreeTwoPairedSavedArchive
public import SymPlGH.Problem.Degree.DegreeTwoProjectedLiveRow
public import SymPlGH.Problem.Degree.DegreeTwoProjectedLiveSelect
public import SymPlGH.Complexity.Structured.FramedListSet

/-!
# Write the selected degree-two host and its new saved row

The archived middle and surviving live host use one fresh owner
index. Every earlier row stays in place. The original exterior
instructions retain their previous meanings when the saved table
gains the new row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_degreeTwoProjectedWrite := natBitEncoding
abbrev DegreeTwoProjectedWrite.Proj := projectedHostLocalInstructionBits
open DegreeTwoProjectedWrite
abbrev Row_degreeTwoProjectedWrite := listBitEncoding Proj
abbrev DegreeTwoProjectedWrite.Live := listBitEncoding Row_degreeTwoProjectedWrite
abbrev DegreeTwoProjectedWrite.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev DegreeTwoProjectedWrite.Banks := prodBitEncoding Raw Live
abbrev SavedInput := prodBitEncoding Banks
  (prodBitEncoding archivedHostLocalSlotBits (listBitEncoding projectedHostTokenBits))
abbrev SavedOutput := prodBitEncoding N_degreeTwoProjectedWrite Banks
abbrev DegreeTwoProjectedWrite.Mark := prodBitEncoding liveHostProjectorMarkBits (listBitEncoding unitBitEncoding)
abbrev Exterior := prodBitEncoding (prodBitEncoding Live Live) (prodBitEncoding Row_degreeTwoProjectedWrite Row_degreeTwoProjectedWrite)
abbrev Payload_degreeTwoProjectedWrite := prodBitEncoding Mark Exterior
abbrev LiveInput := prodBitEncoding Live (prodBitEncoding N_degreeTwoProjectedWrite Payload_degreeTwoProjectedWrite)
abbrev Input_degreeTwoProjectedWrite := prodBitEncoding SavedInput LiveInput
abbrev Output_degreeTwoProjectedWrite := prodBitEncoding SavedOutput Live

/-- The input of the projected write. -/
abbrev DegreeTwoProjectedWriteInput :=
  DegreeTwoSavedArchiveAppendInput × (List (List ProjectedHostLocalInstruction) × (ℕ ×
    ((LiveHostProjectorMark × List Unit) ×
      ((List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
        (List ProjectedHostLocalInstruction × List ProjectedHostLocalInstruction)))))

/-- The result of the projected write. -/
abbrev DegreeTwoProjectedWriteResult :=
  (ℕ × (List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction))) ×
    List (List ProjectedHostLocalInstruction)

/-- Append both saved tapes and update the selected live row only.
The live reference takes its index directly from the saved writer. -/
def degreeTwoProjectedWriteProgram :
    Program DegreeTwoProjectedWriteInput DegreeTwoProjectedWriteResult Input_degreeTwoProjectedWrite Output_degreeTwoProjectedWrite := by
  let saved := degreeTwoSavedArchiveAppendProgram.comp (projectFirst SavedInput LiveInput)
  let liveSide := projectSecond SavedInput LiveInput
  let current := (projectFirst Live (prodBitEncoding N_degreeTwoProjectedWrite Payload_degreeTwoProjectedWrite)).comp liveSide
  let known := (projectSecond Live (prodBitEncoding N_degreeTwoProjectedWrite Payload_degreeTwoProjectedWrite)).comp liveSide
  let row := (projectFirst N_degreeTwoProjectedWrite Payload_degreeTwoProjectedWrite).comp known
  let owner := (projectFirst N_degreeTwoProjectedWrite Banks).comp saved
  let recipe := (projectSecond N_degreeTwoProjectedWrite Payload_degreeTwoProjectedWrite).comp known
  let emitted := degreeTwoProjectedLiveRowProgram.comp ((row.fanout owner).fanout recipe)
  exact saved.fanout ((setFramedList Row_degreeTwoProjectedWrite).comp (emitted.fanout current))

private abbrev Step := fieldedCheckerboardStepBits
private abbrev Hints := listBitEncoding unitBitEncoding
private abbrev Recipe := prodBitEncoding Hints Exterior

end SymPlGH.Record
