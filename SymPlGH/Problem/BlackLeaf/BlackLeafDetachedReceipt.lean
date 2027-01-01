module

public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenStackArgument
public import SymPlGH.Problem.BlackLeaf.BlackLeafDetachedRecordData

/-!
# Record the detached completion of a chronological black leaf
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source.MapCode SymPlGH.Complexity.Structured

abbrev N_blackLeafDetachedReceipt := natBitEncoding
private abbrev Pair := prodBitEncoding N_blackLeafDetachedReceipt N_blackLeafDetachedReceipt
abbrev B_blackLeafDetachedReceipt := boolBitEncoding
abbrev BlackLeafDetachedReceipt.Frozen := blackLeafFrozenStackInputBits
open BlackLeafDetachedReceipt
abbrev BlackLeafDetachedReceipt.Stack := blackLeafStackRuntimeInputBits
abbrev BlackLeafDetachedReceipt.Paid := blackLeafStackRuntimeOutputBits

abbrev Norm_blackLeafDetachedReceipt := prodBitEncoding Paid N_blackLeafDetachedReceipt
abbrev BlackLeafDetachedReceipt.Receipt := blackLeafDetachedOwnerReceiptBits
abbrev BlackLeafDetachedReceipt.Replay := prodBitEncoding Frozen Paid

def makeDetachedReceipt : Program ((BlackLeafStackRuntimeOutput × ℕ) ×
    (BlackLeafFrozenStackInput × BlackLeafStackRuntimeOutput)) BlackLeafDetachedOwnerReceipt
    (prodBitEncoding Norm_blackLeafDetachedReceipt Replay) Receipt := by
  let reply := projectFirst Norm_blackLeafDetachedReceipt Replay
  let previous := projectSecond Norm_blackLeafDetachedReceipt Replay
  let frozen := (projectFirst Frozen Paid).comp previous
  let paid := (projectSecond Frozen Paid).comp previous
  let tip := (projectSecond blackBigonStackRetainedOutputBits blackLeafNumberedTipBits).comp paid
  let flag := (projectFirst N_blackLeafDetachedReceipt groupedWordStateBits).comp tip
  let handle := (projectSecond addressedWordBits N_blackLeafDetachedReceipt).comp ((projectSecond N_blackLeafDetachedReceipt groupedWordStateBits).comp tip)
  let row := listBitEncoding archivedHostLocalInstructionBits
  let archive := listBitEncoding row
  let live := prodBitEncoding boundHostStateBits
    (prodBitEncoding (listBitEncoding (listBitEncoding projectedHostLocalInstructionBits))
      (listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)))
  let old := prodBitEncoding fieldedCheckerboardStepBits live
  let frame := (projectFirst (blackLeafResolvedFreezeInputBits liveCornerLiteralRootInputBits)
    (prodBitEncoding groupedWordStateBits (listBitEncoding N_blackLeafDetachedReceipt))).comp frozen
  let step := (projectFirst fieldedCheckerboardStepBits live).comp
    ((projectFirst old (prodBitEncoding archive liveCornerLiteralRootInputBits)).comp frame)
  let raw := (projectFirst archive liveCornerLiteralRootInputBits).comp
    ((projectSecond old (prodBitEncoding archive liveCornerLiteralRootInputBits)).comp frame)
  let mark := (projectFirst liveHostProjectorMarkBits liveHostProjectorMarkBits).comp
    (blackBigonProjectedMarksProgram.comp step)
  let shore := (projectFirst B_blackLeafDetachedReceipt N_blackLeafDetachedReceipt).comp mark
  let index := (lengthFramedList row).comp raw
  let inverse := (projectSecond Paid N_blackLeafDetachedReceipt).comp reply
  exact (flag.fanout shore).fanout (index.fanout (handle.fanout inverse))

variable {Context : Type} (context : BitEncoding Context)

/-- Run the closed norm comparison on the settled host argument.
The detached row retains the chronological root. The temporary bent
word used by the comparison does not allocate a shared address. -/
def blackLeafDetachedChoiceProgram
    (select : Program (Context × BlackLeafStackRuntimeInput) (Option (BlackLeafStackRuntimeOutput × ℕ))
      (prodBitEncoding context Stack) (optionBitEncoding Norm_blackLeafDetachedReceipt)) :
    Program (Context × (BlackLeafFrozenStackInput × BlackLeafStackRuntimeOutput))
      (Option BlackLeafDetachedOwnerReceipt) (prodBitEncoding context Replay) (optionBitEncoding Receipt) := by
  let original := projectSecond context Replay
  let ask := select.comp ((projectFirst context Replay).fanout
    (blackLeafFrozenStackArgumentProgram.comp ((projectFirst Frozen Paid).comp original)))
  let prepared : BlackBigonStackRetainedOutput := ((.empty,[],[],[]),([],[]))
  let default : BlackLeafStackRuntimeOutput × ℕ := ((prepared,0,[],0),0)
  let retained := (mapOptionWithRetained makeDetachedReceipt default).comp (ask.fanout original)
  exact (mapOptionProgram (projectSecond Norm_blackLeafDetachedReceipt Receipt) (default,((0,false),0,0,0))).comp retained

end SymPlGH.Record
