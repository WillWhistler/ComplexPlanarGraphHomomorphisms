module

public import SymPlGH.Problem.Degree.DegreeTwoProjectedSavedRoot
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Write the degree-two archive from the measured COPY layout

The original projected middle uses the retired root's literal
layout once at the centre. All older fringe addresses and paid
strip instructions remain in their original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_degreeTwoSavedRootInstructions := natBitEncoding
abbrev B_degreeTwoSavedRootInstructions := boolBitEncoding
abbrev DegreeTwoSavedRootInstructions.Mark := liveHostProjectorMarkBits
open DegreeTwoSavedRootInstructions
abbrev DegreeTwoSavedRootInstructions.Proj := projectedHostLeafBits
abbrev ProjToken := projectedHostTokenBits
abbrev DegreeTwoSavedRootInstructions.Fringe := archivedHostFringeBits
abbrev DegreeTwoSavedRootInstructions.Archived := archivedHostTokenBits
abbrev DegreeTwoSavedRootInstructions.Inst := archivedHostLocalInstructionBits
abbrev ProjTag := optionBitEncoding Proj
abbrev DegreeTwoSavedRootInstructions.OldTag := optionBitEncoding Fringe
abbrev DegreeTwoSavedRootInstructions.Choices := listBitEncoding unitBitEncoding
abbrev ProjLeaf := prodBitEncoding ProjTag Choices
abbrev DegreeTwoSavedRootInstructions.OldLeaf := prodBitEncoding OldTag Choices
abbrev DegreeTwoSavedRootInstructions.Op := sumBitEncoding (prodBitEncoding N_degreeTwoSavedRootInstructions Choices) (prodBitEncoding unitBitEncoding Choices)
abbrev Output_degreeTwoSavedRootInstructions := optionBitEncoding Archived
abbrev DegreeTwoSavedRootInstructions.Tape := listBitEncoding Inst
abbrev ProjTape := listBitEncoding ProjToken

def keepArchivedTokenProgram : Program ProjectedHostToken (Option ArchivedHostToken) ProjToken Output_degreeTwoSavedRootInstructions := by
  let tag := projectFirst ProjTag Choices
  let hints := projectSecond ProjTag Choices
  let selector := twoWaySumProgram (constant Fringe B_degreeTwoSavedRootInstructions false) (constant Mark B_degreeTwoSavedRootInstructions true)
  let absent := (optionGetD B_degreeTwoSavedRootInstructions false).comp ((mapOptionProgram selector (.inr (false,0))).comp tag)
  let stored := twoWaySumProgram (optionSome Fringe) (constant Mark OldTag none)
  let selected := (optionGetD OldTag none).comp ((mapOptionProgram stored (.inr (false,0))).comp tag)
  let ordinary := (optionSome Archived).comp ((sumInl OldLeaf Op).comp (selected.fanout hints))
  let leaf := (selectByBool Output_degreeTwoSavedRootInstructions).comp (absent.fanout ((constant ProjLeaf Output_degreeTwoSavedRootInstructions none).fanout ordinary))
  exact twoWaySumProgram leaf ((optionSome Archived).comp (sumInr OldLeaf Op))

def retireInstructionProgram :
    Program (List ArchivedHostLocalInstruction × ProjectedHostToken) (List ArchivedHostLocalInstruction)
      (prodBitEncoding Tape ProjToken) Tape := by
  let read := keepArchivedTokenProgram.comp (projectSecond Tape ProjToken)
  let kept := (optionGetD Archived (.inl (none,[]))).comp read
  let literal := (singletonFramedList Inst).comp ((sumInl Archived N_degreeTwoSavedRootInstructions).comp kept)
  exact (selectByBool Tape).comp (((optionIsSome Archived).comp read).fanout
    (literal.fanout (projectFirst Tape ProjToken)))

/-- Compile the current open middle with the actual COPY layout
selected at its central flag. The other tokens use their old
fringe and strip names directly. -/
def degreeTwoSavedRootInstructionsProgram :
    Program (ArchivedHostLocalSlot × List ProjectedHostToken) (List ArchivedHostLocalInstruction)
      (prodBitEncoding archivedHostLocalSlotBits ProjTape) Tape :=
  let layout := projectFirst archivedHostLocalSlotBits ProjTape
  let word := projectSecond archivedHostLocalSlotBits ProjTape
  let saved := archivedHostLocalSlotProgram.comp layout
  (flattenFramedList Inst).comp ((retainedWordRow retireInstructionProgram).comp (saved.fanout word))

end SymPlGH.Record
