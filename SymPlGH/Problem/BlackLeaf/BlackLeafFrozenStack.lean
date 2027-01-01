module

public import SymPlGH.Problem.BlackLeaf.BlackLeafLiveCornerFreeze
public import SymPlGH.Problem.BlackLeaf.BlackLeafStackRuntimeRead

/-!
# Use the frozen host for the numbered black-leaf replay

The newly frozen projected row is literal. The stack replay reads
that row and uses the original COPY directory of the same cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.NativeOwner SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafFrozenStack := natBitEncoding
abbrev Names_blackLeafFrozenStack := listBitEncoding N_blackLeafFrozenStack
abbrev Row_blackLeafFrozenStack := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_blackLeafFrozenStack := listBitEncoding Row_blackLeafFrozenStack
abbrev BlackLeafFrozenStack.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
open BlackLeafFrozenStack
abbrev BlackLeafFrozenStack.Step := fieldedCheckerboardStepBits
abbrev State_blackLeafFrozenStack := boundHostStateBits
abbrev BlackLeafFrozenStack.Banks := prodBitEncoding Rows_blackLeafFrozenStack Rows_blackLeafFrozenStack
abbrev BlackLeafFrozenStack.Command := prodBitEncoding Step (prodBitEncoding State_blackLeafFrozenStack Banks)
abbrev BlackLeafFrozenStack.Layout := liveCornerLayoutInputBits
abbrev Context_blackLeafFrozenStack := liveCornerLiteralRootInputBits
abbrev BlackLeafFrozenStack.Request := blackLeafResolvedFreezeInputBits Context_blackLeafFrozenStack
abbrev BlackLeafFrozenStack.Frozen := blackLeafResolvedFreezeOutputBits
abbrev BlackLeafFrozenStack.Words := prodBitEncoding groupedWordStateBits Names_blackLeafFrozenStack
abbrev Input_blackLeafFrozenStack := prodBitEncoding Request Words
abbrev Retained_blackLeafFrozenStack := prodBitEncoding Frozen Input_blackLeafFrozenStack
abbrev BlackLeafFrozenStack.Stack := optionBitEncoding blackLeafStackRuntimeOutputBits

/-- The input of the frozen stack replay. -/
abbrev BlackLeafFrozenStackInput := BlackLeafResolvedFreezeInput LiveCornerLiteralRootInput ×
  (GroupedWordState × List ℕ)

/-- The output of the frozen stack replay. -/
abbrev BlackLeafFrozenStackOutput := BlackLeafResolvedFreezeOutput × Option BlackLeafStackRuntimeOutput

/-- The bit encoding of `BlackLeafFrozenStackInput`. -/
abbrev blackLeafFrozenStackInputBits : BitEncoding BlackLeafFrozenStackInput := Input_blackLeafFrozenStack

/-- The bit encoding of `BlackLeafFrozenStackOutput`, as pairs of `Frozen` and `Stack`. -/
abbrev blackLeafFrozenStackOutputBits : BitEncoding BlackLeafFrozenStackOutput := prodBitEncoding Frozen Stack

/-- Read the host tape saved at this frozen cut. -/
def blackLeafFrozenStackArgument : Program (BlackLeafResolvedFreezeOutput × BlackLeafFrozenStackInput)
    BlackLeafStackRuntimeInput Retained_blackLeafFrozenStack blackLeafStackRuntimeInputBits := by
  let source := (projectFirst Request Words).comp (projectSecond Frozen Input_blackLeafFrozenStack)
  let command := (projectFirst Command (prodBitEncoding Raw Context_blackLeafFrozenStack)).comp source
  let step := (projectFirst Step (prodBitEncoding State_blackLeafFrozenStack Banks)).comp command
  let saved := (projectFirst Rows_blackLeafFrozenStack Rows_blackLeafFrozenStack).comp
    ((projectSecond State_blackLeafFrozenStack Banks).comp ((projectSecond Step (prodBitEncoding State_blackLeafFrozenStack Banks)).comp command))
  let number := (lengthFramedList Row_blackLeafFrozenStack).comp saved
  let archive := (projectSecond Raw Rows_blackLeafFrozenStack).comp
    ((projectSecond (prodBitEncoding N_blackLeafFrozenStack (prodBitEncoding State_blackLeafFrozenStack Rows_blackLeafFrozenStack)) (prodBitEncoding Raw Rows_blackLeafFrozenStack)).comp
      (projectFirst Frozen Input_blackLeafFrozenStack))
  let fresh := (selectFramedListGetD Row_blackLeafFrozenStack []).comp (number.fanout archive)
  let token := projectedHostTokenBits
  let tape := (AddressedPostorder.resolveRowProgram token).comp
    ((constant Retained_blackLeafFrozenStack (listBitEncoding (listBitEncoding token)) []).fanout fresh)
  let context := (projectSecond Raw Context_blackLeafFrozenStack).comp
    ((projectSecond Command (prodBitEncoding Raw Context_blackLeafFrozenStack)).comp source)
  let layout := (projectSecond N_blackLeafFrozenStack Layout).comp context
  let roots := rootRosterBits
  let paths := prodBitEncoding decoderStripPathsBits decoderStripPathsBits
  let sites := (projectFirst (prodBitEncoding roots rootFringeDirectoryBits) paths).comp layout
  let contours := (projectFirst roots rootFringeDirectoryBits).comp sites
  let directory := (projectSecond roots rootFringeDirectoryBits).comp sites
  let handles := (projectFirst Names_blackLeafFrozenStack (listBitEncoding boolBitEncoding)).comp directory
  let words := (projectSecond Request Words).comp (projectSecond Frozen Input_blackLeafFrozenStack)
  let group := (projectFirst groupedWordStateBits Names_blackLeafFrozenStack).comp words
  let registry := (projectSecond groupedWordStateBits Names_blackLeafFrozenStack).comp words
  exact ((group.fanout (handles.fanout registry)).fanout (step.fanout tape)).fanout contours

attribute [local irreducible] blackLeafResolvedFreezeProgram blackLeafStackRuntimeProgram

/-- Freeze once and run the paid stack replay on the
fresh projected row at the old archive length. -/
def blackLeafFrozenStackRuntimeProgram :
    Program BlackLeafFrozenStackInput BlackLeafFrozenStackOutput Input_blackLeafFrozenStack blackLeafFrozenStackOutputBits := by
  let frozen := blackLeafLiveCornerFreezeProgram.comp (projectFirst Request Words)
  let replay := blackLeafStackRuntimeProgram.comp blackLeafFrozenStackArgument
  exact ((projectFirst Frozen Input_blackLeafFrozenStack).fanout replay).comp (frozen.fanout (Program.identity Input_blackLeafFrozenStack))

/-- The sorted output of the frozen stack replay. -/
abbrev BlackLeafFrozenSortedStackOutput :=
  BlackLeafResolvedFreezeOutput × Option BlackLeafStackSortedRuntimeOutput

/-- The bit encoding of `BlackLeafFrozenSortedStackOutput`. -/
abbrev blackLeafFrozenSortedStackOutputBits : BitEncoding BlackLeafFrozenSortedStackOutput :=
  prodBitEncoding Frozen (optionBitEncoding blackLeafStackSortedRuntimeOutputBits)

/-- Read the same resolved host while retaining the original
ordered leaves of the two paid groups. -/
def blackLeafFrozenSortedStackProgram :
    Program BlackLeafFrozenStackInput BlackLeafFrozenSortedStackOutput Input_blackLeafFrozenStack blackLeafFrozenSortedStackOutputBits := by
  let frozen := blackLeafLiveCornerFreezeProgram.comp (projectFirst Request Words)
  let replay := blackLeafStackSortedRuntimeProgram.comp blackLeafFrozenStackArgument
  exact ((projectFirst Frozen Input_blackLeafFrozenStack).fanout replay).comp (frozen.fanout (Program.identity Input_blackLeafFrozenStack))

end SymPlGH.Record
