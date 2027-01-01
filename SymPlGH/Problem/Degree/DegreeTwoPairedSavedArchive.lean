module

public import SymPlGH.Problem.Degree.DegreeTwoSavedRootInstructions
public import SymPlGH.Problem.ArchivedHostPhysicalTrees
public import SymPlGH.Problem.White.WhiteBigonProjectedArchiveAppend

/-!
# Append both saved host rows at the same original owner

The saved degree-two arc has the same original decoder and
strip names in both tapes. The projected tape can hold later
live corner labels. This saved row contains the retired root
and retains the old archives in their order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_degreeTwoPairedSavedArchive := natBitEncoding
abbrev RToken := archivedHostTokenBits
abbrev PToken := projectedHostTokenBits
abbrev DegreeTwoPairedSavedArchive.Raw := archivedHostLocalInstructionBits
open DegreeTwoPairedSavedArchive
abbrev DegreeTwoPairedSavedArchive.Proj := projectedHostLocalInstructionBits
abbrev DegreeTwoPairedSavedArchive.RawRow := listBitEncoding Raw
abbrev ProjRow := listBitEncoding Proj
abbrev RArchive := listBitEncoding RawRow
abbrev PArchive := listBitEncoding ProjRow
abbrev DegreeTwoPairedSavedArchive.Choices := listBitEncoding unitBitEncoding
abbrev DegreeTwoPairedSavedArchive.OldTag := optionBitEncoding archivedHostFringeBits
abbrev NewTag := optionBitEncoding projectedHostLeafBits
abbrev DegreeTwoPairedSavedArchive.Branch := sumBitEncoding (prodBitEncoding N_degreeTwoPairedSavedArchive Choices) (prodBitEncoding unitBitEncoding Choices)
private abbrev OldLeaf := prodBitEncoding OldTag Choices
abbrev NewLeaf := prodBitEncoding NewTag Choices

def archivedTokenWithProjectorMarksProgram : Program ArchivedHostToken ProjectedHostToken RToken PToken :=
  let tag := (mapOptionProgram (sumInl archivedHostFringeBits liveHostProjectorMarkBits) (0,false,0)).comp
    (projectFirst OldTag Choices)
  twoWaySumProgram ((sumInl NewLeaf Branch).comp (tag.fanout (projectSecond OldTag Choices))) (sumInr NewLeaf Branch)

/-- The polynomial-time program sending `instruction` to `archivedInstructionWithProjectorMarks
    instruction`. -/
def archivedInstructionWithProjectorMarksProgram : Program ArchivedHostLocalInstruction ProjectedHostLocalInstruction
    Raw Proj :=
  twoWaySumProgram ((sumInl PToken N_degreeTwoPairedSavedArchive).comp archivedTokenWithProjectorMarksProgram) (sumInr PToken N_degreeTwoPairedSavedArchive)

/-- The input of the archive append. -/
abbrev DegreeTwoSavedArchiveAppendInput :=
  (List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
    (ArchivedHostLocalSlot × List ProjectedHostToken)

abbrev DegreeTwoPairedSavedArchive.Banks := prodBitEncoding RArchive PArchive
abbrev Payload_degreeTwoPairedSavedArchive := prodBitEncoding archivedHostLocalSlotBits (listBitEncoding PToken)
abbrev Input_degreeTwoPairedSavedArchive := prodBitEncoding Banks Payload_degreeTwoPairedSavedArchive

/-- Both archive rows use the same literal tape and receive the
same fresh owner index. -/
def appendLiteralHostArchiveProgram : Program
    ((List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
      List ArchivedHostLocalInstruction)
    (ℕ × (List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)))
    (prodBitEncoding Banks RawRow) (prodBitEncoding N_degreeTwoPairedSavedArchive Banks) := by
  let old := projectFirst Banks RawRow
  let raw := (projectFirst RArchive PArchive).comp old
  let projected := (projectSecond RArchive PArchive).comp old
  let saved := projectSecond Banks RawRow
  let written := (mapFramedList archivedInstructionWithProjectorMarksProgram).comp saved
  let rawNext := (appendFramedList RawRow).comp (raw.fanout ((singletonFramedList RawRow).comp saved))
  let projectedNext := (appendFramedList ProjRow).comp (projected.fanout ((singletonFramedList ProjRow).comp written))
  exact ((lengthFramedList RawRow).comp raw).fanout (rawNext.fanout projectedNext)

/-- Append the saved arc to the two paired owner tables.
The fresh index is the actual old archive length. -/
def degreeTwoSavedArchiveAppendProgram : Program DegreeTwoSavedArchiveAppendInput
    (ℕ × (List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)))
    Input_degreeTwoPairedSavedArchive (prodBitEncoding N_degreeTwoPairedSavedArchive Banks) :=
  appendLiteralHostArchiveProgram.comp ((projectFirst Banks Payload_degreeTwoPairedSavedArchive).fanout
    (degreeTwoSavedRootInstructionsProgram.comp (projectSecond Banks Payload_degreeTwoPairedSavedArchive)))

end SymPlGH.Record
