module

public import SymPlGH.Problem.Degree.DegreeTwoSelectedBareSave
public import SymPlGH.Problem.Projected.ProjectedDegreeTwoProductFork
public import SymPlGH.Problem.Degree.DegreeTwoProjectedWrite
/-!
# Install the saved interval in the selected cyclic host

At two bare controls, the saved input is the measured interior
of the cyclic cut. The replacement is based at the retained
projector. Its exterior instructions retain their earlier owners.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_degreeTwoCyclicBareWrite := natBitEncoding
abbrev DegreeTwoCyclicBareWrite.Hints := listBitEncoding unitBitEncoding
open DegreeTwoCyclicBareWrite
abbrev DegreeTwoCyclicBareWrite.Step := fieldedCheckerboardStepBits
abbrev DegreeTwoCyclicBareWrite.Inst := projectedHostLocalInstructionBits
abbrev Row_degreeTwoCyclicBareWrite := listBitEncoding Inst
abbrev Rows_degreeTwoCyclicBareWrite := listBitEncoding Row_degreeTwoCyclicBareWrite
abbrev DegreeTwoCyclicBareWrite.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev DegreeTwoCyclicBareWrite.Banks := prodBitEncoding Raw Rows_degreeTwoCyclicBareWrite
abbrev DegreeTwoCyclicBareWrite.Clock := prodBitEncoding Step (prodBitEncoding Rows_degreeTwoCyclicBareWrite Rows_degreeTwoCyclicBareWrite)
abbrev Payload_degreeTwoCyclicBareWrite := prodBitEncoding Raw archivedHostLocalSlotBits
abbrev DegreeTwoCyclicBareWrite.Save := prodBitEncoding Clock Payload_degreeTwoCyclicBareWrite
abbrev DegreeTwoCyclicBareWrite.Extra := prodBitEncoding Hints Row_degreeTwoCyclicBareWrite
abbrev Input_degreeTwoCyclicBareWrite := prodBitEncoding Save Extra
abbrev DegreeTwoCyclicBareWrite.Archive := prodBitEncoding N_degreeTwoCyclicBareWrite Banks
abbrev DegreeTwoCyclicBareWrite.Tape := listBitEncoding projectedHostTokenBits
abbrev DegreeTwoCyclicBareWrite.SavedAndExterior := prodBitEncoding Archive Tape
abbrev Output_degreeTwoCyclicBareWrite := prodBitEncoding Archive Rows_degreeTwoCyclicBareWrite
private abbrev Mark := liveHostProjectorMarkBits

/-- Use the same selected row and fresh owner emitted by the
cyclic bare save. The exterior row keeps its original local
instructions and the other live rows keep their indices. -/
def degreeTwoCyclicBareWriteProgram :
    Program (DegreeTwoSelectedBareSaveInput × (List Unit × List ProjectedHostLocalInstruction))
      (Option DegreeTwoProjectedWriteResult) Input_degreeTwoCyclicBareWrite (optionBitEncoding Output_degreeTwoCyclicBareWrite) := by
  let input := projectFirst Save Extra
  let clock := (projectFirst Clock Payload_degreeTwoCyclicBareWrite).comp input
  let step := (projectFirst Step (prodBitEncoding Rows_degreeTwoCyclicBareWrite Rows_degreeTwoCyclicBareWrite)).comp clock
  let live := (projectSecond Rows_degreeTwoCyclicBareWrite Rows_degreeTwoCyclicBareWrite).comp ((projectSecond Step (prodBitEncoding Rows_degreeTwoCyclicBareWrite Rows_degreeTwoCyclicBareWrite)).comp clock)
  let written := degreeTwoSelectedBareSaveProgram.comp input
  let index := (projectFirst N_degreeTwoCyclicBareWrite (optionBitEncoding SavedAndExterior)).comp written
  let saved := (projectSecond N_degreeTwoCyclicBareWrite (optionBitEncoding SavedAndExterior)).comp written
  let next := (optionGetD SavedAndExterior ((0,([],[])),[])).comp saved
  let archive := (projectFirst Archive Tape).comp next
  let owner := (projectFirst N_degreeTwoCyclicBareWrite Banks).comp archive
  let extra := projectSecond Save Extra
  let keep := originalProjectedHostMarkProgram.comp (degreeTwoStepFollowingHostProgram.comp step)
  let hints := (projectFirst Hints Row_degreeTwoCyclicBareWrite).comp extra
  let exterior := (singletonFramedList Row_degreeTwoCyclicBareWrite).comp ((projectSecond Hints Row_degreeTwoCyclicBareWrite).comp extra)
  let around := ((constant Input_degreeTwoCyclicBareWrite Rows_degreeTwoCyclicBareWrite []).fanout exterior).fanout (constant Input_degreeTwoCyclicBareWrite (prodBitEncoding Row_degreeTwoCyclicBareWrite Row_degreeTwoCyclicBareWrite) ([],[]))
  let emitted := degreeTwoProjectedLiveRowProgram.comp ((index.fanout owner).fanout ((keep.fanout hints).fanout around))
  let result := archive.fanout ((setFramedList Row_degreeTwoCyclicBareWrite).comp (emitted.fanout live))
  let known := (optionSome Output_degreeTwoCyclicBareWrite).comp result
  exact (selectByBool (optionBitEncoding Output_degreeTwoCyclicBareWrite)).comp
    (((optionIsSome SavedAndExterior).comp saved).fanout
        (known.fanout (constant Input_degreeTwoCyclicBareWrite (optionBitEncoding Output_degreeTwoCyclicBareWrite) none)))

end SymPlGH.Record
