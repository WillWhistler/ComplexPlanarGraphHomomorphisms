module

public import SymPlGH.Problem.Degree.DegreeTwoAddressedExterior
public import SymPlGH.Problem.Degree.DegreeTwoCyclicBareFaces
public import SymPlGH.Problem.Degree.DegreeTwoCyclicBareWrite
/-!
# Write a measured cyclic degree-two archive transition

The exterior of the live update comes directly from the
positioned factors of the selected original row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_degreeTwoAddressedCyclicWrite := natBitEncoding
abbrev DegreeTwoAddressedCyclicWrite.Hints := listBitEncoding unitBitEncoding
open DegreeTwoAddressedCyclicWrite
abbrev DegreeTwoAddressedCyclicWrite.Step := fieldedCheckerboardStepBits
abbrev Row_degreeTwoAddressedCyclicWrite := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_degreeTwoAddressedCyclicWrite := listBitEncoding Row_degreeTwoAddressedCyclicWrite
abbrev Raw_degreeTwoAddressedCyclicWrite := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev DegreeTwoAddressedCyclicWrite.Clock := prodBitEncoding Step (prodBitEncoding Rows_degreeTwoAddressedCyclicWrite Rows_degreeTwoAddressedCyclicWrite)
abbrev Payload_degreeTwoAddressedCyclicWrite := prodBitEncoding Raw_degreeTwoAddressedCyclicWrite archivedHostLocalSlotBits
abbrev DegreeTwoAddressedCyclicWrite.Save := prodBitEncoding Clock Payload_degreeTwoAddressedCyclicWrite
abbrev Input_degreeTwoAddressedCyclicWrite := prodBitEncoding Save Hints
abbrev Output_degreeTwoAddressedCyclicWrite := prodBitEncoding (prodBitEncoding N_degreeTwoAddressedCyclicWrite (prodBitEncoding Raw_degreeTwoAddressedCyclicWrite Rows_degreeTwoAddressedCyclicWrite)) Rows_degreeTwoAddressedCyclicWrite

/-- Run the cyclic bare writer on the computed exterior of its
selected row, with the same archive input and retained flag. -/
def degreeTwoAddressedCyclicWriteProgram :
    Program (DegreeTwoSelectedBareSaveInput × List Unit)
      (Option DegreeTwoProjectedWriteResult) Input_degreeTwoAddressedCyclicWrite (optionBitEncoding Output_degreeTwoAddressedCyclicWrite) :=
  let saved := projectFirst Save Hints
  let clock := (projectFirst Clock Payload_degreeTwoAddressedCyclicWrite).comp saved
  let exterior := (projectSecond N_degreeTwoAddressedCyclicWrite (optionBitEncoding Row_degreeTwoAddressedCyclicWrite)).comp
    (degreeTwoSelectedAddressedExteriorProgram.comp clock)
  let row := (optionGetD Row_degreeTwoAddressedCyclicWrite []).comp exterior
  let write := degreeTwoCyclicBareWriteProgram.comp (saved.fanout ((projectSecond Save Hints).fanout row))
  (selectByBool (optionBitEncoding Output_degreeTwoAddressedCyclicWrite)).comp
    (((optionIsSome Row_degreeTwoAddressedCyclicWrite).comp exterior).fanout (write.fanout (constant Input_degreeTwoAddressedCyclicWrite (optionBitEncoding Output_degreeTwoAddressedCyclicWrite) none)))

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev CutInput := FieldedEvenEdgefulInput R
private abbrev source (x : CutInput R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : CutInput R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoProjectedLiveSelectProgram degreeTwoCyclicBareWriteProgram degreeTwoAddressedCyclicWriteProgram
  degreeTwoSelectedAddressedExteriorProgram degreeTwoSelectedProjectedBareArcsProgram
  degreeTwoStepFollowingHostProgram degreeTwoStepAnchorProgram degreeTwoStepRootCutsProgram

end SymPlGH.Record
