module

public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenGraft
public import SymPlGH.Problem.BlackLeaf.BlackLeafBaseFanCommands
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOuterFold

/-!
# Replay the live base stack of the same paid black leaf

The live fan starts from the word table already used for the
completed tip and the aliases of its two-stack receipt. Its new
paths extend that table and preserve the paid graft and archives.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_blackLeafFrozenBaseFan := natBitEncoding
abbrev BlackLeafFrozenBaseFan.Names := listBitEncoding N_blackLeafFrozenBaseFan
open BlackLeafFrozenBaseFan
abbrev Pair_blackLeafFrozenBaseFan := prodBitEncoding N_blackLeafFrozenBaseFan N_blackLeafFrozenBaseFan
abbrev BlackLeafFrozenBaseFan.Step := fieldedCheckerboardStepBits
abbrev Roots_blackLeafFrozenBaseFan := rootRosterBits
abbrev State_blackLeafFrozenBaseFan := boundHostStateBits
abbrev Rows_blackLeafFrozenBaseFan := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev BlackLeafFrozenBaseFan.Banks := prodBitEncoding Rows_blackLeafFrozenBaseFan Rows_blackLeafFrozenBaseFan
abbrev BlackLeafFrozenBaseFan.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev Context_blackLeafFrozenBaseFan := liveCornerLiteralRootInputBits
abbrev BlackLeafFrozenBaseFan.Request := blackLeafResolvedFreezeInputBits Context_blackLeafFrozenBaseFan
abbrev BlackLeafFrozenBaseFan.Words := prodBitEncoding groupedWordStateBits Names
abbrev BlackLeafFrozenBaseFan.Stack := blackLeafFrozenStackInputBits
abbrev BlackLeafFrozenBaseFan.Paid := blackLeafStackRuntimeOutputBits
abbrev BlackLeafFrozenBaseFan.Graft := blackLeafFrozenGraftOutputBits
abbrev BlackLeafFrozenBaseFan.Outer := blackBigonStackFanOuterStateBits
abbrev BlackLeafFrozenBaseFan.Orders := listBitEncoding (listBitEncoding boolBitEncoding)
abbrev BlackLeafFrozenBaseFan.Cap := unaryNatBitEncoding
abbrev Measures := prodBitEncoding Names (prodBitEncoding Cap Orders)
abbrev BlackLeafFrozenBaseFan.Frame := prodBitEncoding Stack Measures
abbrev BlackLeafFrozenBaseFan.Read := prodBitEncoding Graft Frame
abbrev BlackLeafFrozenBaseFan.Result := prodBitEncoding Graft (prodBitEncoding Cap Outer)
abbrev StepState := prodBitEncoding Step (prodBitEncoding Roots_blackLeafFrozenBaseFan N_blackLeafFrozenBaseFan)
abbrev BlackLeafFrozenBaseFan.Carry := blackBigonStackFanCarryBits
abbrev BlackLeafFrozenBaseFan.Paths := decoderStripPathsBits
abbrev BlackLeafFrozenBaseFan.FanInput := prodBitEncoding (prodBitEncoding Cap Outer) (listBitEncoding blackBigonStackFanCommandBits)

/-- The input of the frozen base fan. -/
abbrev BlackLeafFrozenBaseFanInput := BlackLeafFrozenStackInput × (List ℕ × (ℕ × List (List Bool)))
/-- The output of the frozen base fan. -/
abbrev BlackLeafFrozenBaseFanOutput := BlackLeafFrozenGraftOutput × (ℕ × BlackBigonStackFanOuterState)

/-- The bit encoding of `BlackLeafFrozenBaseFanInput`. -/
abbrev blackLeafFrozenBaseFanInputBits : BitEncoding BlackLeafFrozenBaseFanInput := Frame
/-- The bit encoding of `BlackLeafFrozenBaseFanOutput`. -/
abbrev blackLeafFrozenBaseFanOutputBits : BitEncoding BlackLeafFrozenBaseFanOutput := Result

/-- Apply the common measured fan loop to the surviving base visit
list of the exact same paid tag-two output. -/
def blackLeafBaseFanInputProgram : Program (BlackLeafFrozenGraftOutput × BlackLeafFrozenBaseFanInput)
    ((ℕ × BlackBigonStackFanOuterState) × List BlackBigonStackFanCommand) Read FanInput := by
  let source := projectSecond Graft Frame
  let stack := (projectFirst Stack Measures).comp source
  let measure := (projectSecond Stack Measures).comp source
  let request := (projectFirst Request Words).comp stack
  let command := (projectFirst (prodBitEncoding Step (prodBitEncoding State_blackLeafFrozenBaseFan Banks))
      (prodBitEncoding Raw Context_blackLeafFrozenBaseFan)).comp request
  let step := (projectFirst Step (prodBitEncoding State_blackLeafFrozenBaseFan Banks)).comp command
  let state := (projectFirst State_blackLeafFrozenBaseFan Banks).comp ((projectSecond Step (prodBitEncoding State_blackLeafFrozenBaseFan Banks)).comp command)
  let storage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp state
  let dir := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let fresh := (lengthFramedList N_blackLeafFrozenBaseFan).comp ((projectFirst Names (listBitEncoding boolBitEncoding)).comp dir)
  let context := (projectSecond Raw Context_blackLeafFrozenBaseFan).comp ((projectSecond (prodBitEncoding Step (prodBitEncoding State_blackLeafFrozenBaseFan Banks))
    (prodBitEncoding Raw Context_blackLeafFrozenBaseFan)).comp request)
  let layout := (projectSecond N_blackLeafFrozenBaseFan liveCornerLayoutInputBits).comp context
  let roots := (projectFirst Roots_blackLeafFrozenBaseFan rootFringeDirectoryBits).comp
    ((projectFirst (prodBitEncoding Roots_blackLeafFrozenBaseFan rootFringeDirectoryBits) (prodBitEncoding Paths Paths)).comp layout)
  let paths := (projectSecond (prodBitEncoding Roots_blackLeafFrozenBaseFan rootFringeDirectoryBits) (prodBitEncoding Paths Paths)).comp layout
  let grafted := projectFirst Graft Frame
  let paid := (projectFirst Paid (prodBitEncoding Roots_blackLeafFrozenBaseFan blackLeafResolvedFreezeOutputBits)).comp grafted
  let tip := (projectSecond blackBigonStackRetainedOutputBits blackLeafNumberedTipBits).comp paid
  let words := (projectFirst addressedWordBits N_blackLeafFrozenBaseFan).comp ((projectSecond N_blackLeafFrozenBaseFan groupedWordStateBits).comp tip)
  let receipt := ((projectFirst blackBigonStackReplayOutputBits blackBigonStackRetainedArcBits).comp
    (projectFirst blackBigonStackRetainedOutputBits blackLeafNumberedTipBits)).comp paid
  let visits := listBitEncoding Pair_blackLeafFrozenBaseFan
  let registry := (projectFirst Names (prodBitEncoding visits visits)).comp
    ((projectSecond blackBigonProjectedReplayOutputBits (prodBitEncoding Names (prodBitEncoding visits visits))).comp
        receipt)
  let corners := (projectFirst Names (prodBitEncoding Cap Orders)).comp measure
  let counted := (projectSecond Names (prodBitEncoding Cap Orders)).comp measure
  let cap := (projectFirst Cap Orders).comp counted
  let orders := (projectSecond Cap Orders).comp counted
  let carry := (words.fanout corners).fanout (((projectFirst Paths Paths).comp paths).fanout registry)
  let clock : Program _ _ Read StepState := step.fanout (roots.fanout fresh)
  let initial : Program _ _ Read Outer := (clock.fanout
      ((optionSome Carry).comp carry)).fanout ((projectSecond Paths Paths).comp paths)
  let fan := blackLeafBaseFanCommandsProgram.comp ((step.fanout receipt).fanout orders)
  exact (cap.fanout initial).fanout fan

def replayBaseFan : Program (BlackLeafFrozenGraftOutput × BlackLeafFrozenBaseFanInput)
    (ℕ × BlackBigonStackFanOuterState) Read (prodBitEncoding Cap Outer) :=
  blackBigonStackFanOuterFoldProgram.comp blackLeafBaseFanInputProgram

attribute [local irreducible] blackBigonStackFanOuterFoldProgram blackLeafBaseFanCommandsProgram

/-- Keep the actual tip and one-graft base result alongside the
extended word and refreshed path banks of the surviving root. -/
def blackLeafFrozenBaseFanProgram : Program BlackLeafFrozenBaseFanInput (Option BlackLeafFrozenBaseFanOutput)
    Frame (optionBitEncoding Result) :=
  (mapOptionWithRetained replayBaseFan default).comp
    ((blackLeafFrozenGraftProgram.comp (projectFirst Stack Measures)).fanout (Program.identity Frame))

attribute [local irreducible] blackLeafFrozenGraftProgram

end SymPlGH.Record
