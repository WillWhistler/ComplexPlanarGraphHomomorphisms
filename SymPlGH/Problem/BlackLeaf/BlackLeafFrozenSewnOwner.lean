module

public import SymPlGH.Problem.BlackLeaf.BlackLeafPairedOwner
public import SymPlGH.Problem.BlackLeaf.BlackLeafCommonOwnerScope
public import SymPlGH.Problem.BlackLeaf.BlackLeafSewnNormSource

/-!
# Issue a sewn operand at the measured retiring cut

The frozen replay gives the paid host order and the retiring
word. The original corner chart binds both factors before the
grouped COPY and the selected local norm stencil are appended.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen

abbrev N_blackLeafFrozenSewnOwner := natBitEncoding
abbrev BlackLeafFrozenSewnOwner.Names := listBitEncoding N_blackLeafFrozenSewnOwner
open BlackLeafFrozenSewnOwner
abbrev BlackLeafFrozenSewnOwner.Slot := blackLeafRecordSlotBits
/-- Helper `Slots` of this file. -/
abbrev blackLeafFrozenSewnOwnerSlots := listBitEncoding Slot
abbrev BlackLeafFrozenSewnOwner.Dir := listBitEncoding (optionBitEncoding Slot)
abbrev BlackLeafFrozenSewnOwner.Scope := prodBitEncoding Names Names
/-- Helper `Labels` of this file. -/
abbrev blackLeafFrozenSewnOwnerLabels := listBitEncoding labelOccurrenceBits
/-- Helper `AtSeam` of this file. -/
abbrev blackLeafFrozenSewnOwnerAtSeam := prodBitEncoding (prodBitEncoding blackLeafFrozenSewnOwnerLabels blackLeafFrozenSewnOwnerLabels) Names
abbrev BlackLeafFrozenSewnOwner.Step := fieldedCheckerboardStepBits
abbrev BlackLeafFrozenSewnOwner.Run := blackLeafStackSortedRuntimeOutputBits
abbrev BlackLeafFrozenSewnOwner.Frozen := blackLeafResolvedFreezeOutputBits
abbrev BlackLeafFrozenSewnOwner.Replay := blackLeafFrozenStackInputBits
abbrev BlackLeafFrozenSewnOwner.Paid := prodBitEncoding Slot Slot
abbrev BlackLeafFrozenSewnOwner.Placed := prodBitEncoding Dir Paid

variable {Kind : Type} {a w cols d : ℕ} (kindBits : BitEncoding Kind)
  (kinds : Fin cols → Kind) (ports : Fin 2 ↪ Fin w)

/-- The input of the frozen sewn owner. -/
abbrev BlackLeafFrozenSewnOwnerInput (Kind : Type) (a w cols : ℕ) :=
  BlackLeafFrozenStackInput ×
    (BlackLeafCommonOwnerScopeInput Kind a w cols × (BlackLeafFringeOwnerDirectory ×
      (BlackLeafRecordSlot × BlackLeafRecordSlot)))

local notation "Raw" => ownerCornerInstructionBits kindBits a w cols
local notation "Tape" => prodBitEncoding (listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => Raw)))
  (ownerColumnBits cols)
local notation "Charts" => prodBitEncoding blackLeafFrozenSewnOwnerAtSeam (prodBitEncoding Tape blackLeafFrozenSewnOwnerSlots)
local notation "Context" => prodBitEncoding Charts Placed
local notation "Input" => prodBitEncoding Replay Context
local notation "Query" => blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Tree" => BlackLeafOwnerQuery Kind a w cols
local notation "Operand" => NativeNormOperand Kind a w
local notation "OperandBits" => nativeNormOperandBits (a := a) (w := w) kindBits
local notation "Source" => SewnNormRecordSource (Bool × Kind) a w d
local notation "SourceBits" => sewnNormRecordSourceBits (prodBitEncoding boolBitEncoding kindBits) a w d

def frozenOwnerAtReceipt : Program (BlackLeafStackSortedRuntimeOutput ×
    BlackLeafFrozenSewnOwnerInput Kind a w cols)
    (Option Tree) (prodBitEncoding Run Input) (optionBitEncoding Query) := by
  let context := projectSecond Run Input
  let old := (projectSecond Replay Context).comp context
  let chart := (blackLeafCommonOwnerScopeProgram kindBits).comp ((projectFirst Charts Placed).comp old)
  let bound := blackLeafAddressedRecordStateBits (a := a) (w := w) (cols := cols) kindBits
  let state := (projectFirst bound Scope).comp chart
  let scope := (projectSecond bound Scope).comp chart
  let placed := (projectSecond Charts Placed).comp old
  let directory := (projectFirst Dir Paid).comp placed
  let slots := (projectSecond Dir Paid).comp placed
  let read := (projectFirst Replay Context).comp context
  let Layout := liveCornerLiteralRootInputBits
  let Request := blackLeafResolvedFreezeInputBits Layout
  let word := prodBitEncoding groupedWordStateBits Names
  let HostRows := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
  let ArchiveRows := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
  let command := prodBitEncoding Step (prodBitEncoding boundHostStateBits (prodBitEncoding HostRows HostRows))
  let request := (projectFirst Request word).comp read
  let step := (projectFirst Step (prodBitEncoding boundHostStateBits (prodBitEncoding HostRows HostRows))).comp
    ((projectFirst command (prodBitEncoding ArchiveRows Layout)).comp request)
  let clock := step.fanout (projectFirst Run Input)
  exact (blackLeafPairedOwnerProgram kindBits kinds ports).comp
    (((state.fanout directory).fanout slots).fanout (clock.fanout scope))

def defaultPaidStack : BlackLeafStackSortedRuntimeOutput :=
  ((((.empty,[],[],[]),([],[])),(([],[]),[])),(0,[],0))

/-- The program issuing a sewn operand at the retiring cut. -/
def blackLeafFrozenSewnOwnerProgram (positive : 0 < cols) (col : Fin cols)
    (close : Fin cols → DetachedNormRow Kind a w cols) (trial : Option (Fin cols → DetachedNormRow Kind a w cols))
    (default : Operand) (frame : Program Operand (RecordFrameCode d) OperandBits (recordFrameCodeBits d)) :
    Program (BlackLeafFrozenSewnOwnerInput Kind a w cols) (Option (Tree × Source)) Input
      (optionBitEncoding (prodBitEncoding Query SourceBits)) := by
  let frozen := blackLeafFrozenSortedStackProgram.comp (projectFirst Replay Context)
  let hasRuntime := (projectSecond Frozen (optionBitEncoding Run)).comp frozen
  let issued := (mapOptionWithRetained (frozenOwnerAtReceipt kindBits kinds ports) defaultPaidStack).comp
    (hasRuntime.fanout (Program.identity Input))
  let stored := (optionGetD (prodBitEncoding Run (optionBitEncoding Query)) (defaultPaidStack,none)).comp issued
  let ready := (projectSecond Run (optionBitEncoding Query)).comp stored
  let source := blackLeafSewnNormSourceProgram kindBits positive col close trial default frame
  exact (mapOptionProgram ((Program.identity Query).fanout source) (([],[]),0,[],0)).comp ready

attribute [local irreducible] blackLeafFrozenSortedStackProgram blackLeafPairedOwnerProgram
    blackLeafSewnNormSourceProgram

end SymPlGH.Record
