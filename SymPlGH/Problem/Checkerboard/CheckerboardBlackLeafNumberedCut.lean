module

public import SymPlGH.Problem.BlackLeaf.BlackLeafReplaySewnSelection
public import SymPlGH.Problem.BlackLeaf.BlackLeafPersistentRecord
public import SymPlGH.Problem.Checkerboard.CheckerboardNumberedOwnerBranch

/-!
# Write the detached owner at the numbered black-leaf cut
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.TwoSorted

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k a w cols d : ℕ}
  (kindBits : BitEncoding Kind)

private abbrev N := natBitEncoding
private abbrev Names := listBitEncoding N
private abbrev Numbered := numberedFoldedReplayOwnersBits
private abbrev Step := fieldedCheckerboardStepBits
private abbrev Frozen := blackLeafFrozenStackInputBits
private abbrev Paid := blackLeafStackRuntimeOutputBits
private abbrev Tip := blackLeafNumberedTipBits
private abbrev Receipt := blackLeafDetachedOwnerReceiptBits
private abbrev Choice := prodBitEncoding Tip N

local notation "Core" => CheckerboardReplayState G k
local notation "CoreBits" => checkerboardReplayStateBits G k
local notation "Owners" => BlackLeafReplayOwnerTape Kind a w cols
local notation "OwnerTape" => blackLeafReplayOwnerTapeBits (a := a) (w := w) (cols := cols) kindBits
local notation "Raw" => blackLeafReplayRawTapeBits (a := a) (w := w) (cols := cols) kindBits
local notation "Pair" => prodBitEncoding (CoreBits) OwnerTape
local notation "Move" => ((Core × Owners) × FieldedCheckerboardStep)
local notation "MoveBits" => prodBitEncoding (Pair) Step
local notation "SewnCtx" => blackLeafReplaySewnContextBits (a := a) (w := w) (cols := cols) kindBits
local notation "CutData" => blackLeafReplayCutDataBits (a := a) (w := w) (cols := cols) kindBits
local notation "SewnInput" => blackLeafReplaySewnInputBits (a := a) (w := w) (cols := cols) kindBits
local notation "Owner" => BlackLeafOwnerQuery Kind a w cols
local notation "OwnerBits" => blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Scalar" => ScalarLedger G k
local notation "Fan" => blackLeafBaseFanLedgerOutputBits G k
local notation "Source" => sewnNormRecordSourceBits (prodBitEncoding boolBitEncoding kindBits) a w d
local notation "Operand" => NativeNormOperand Kind a w
local notation "OperandBits" => nativeNormOperandBits (a := a) (w := w) kindBits

variable (measure : Program ((CheckerboardReplayState G k × BlackLeafReplayOwnerTape Kind a w cols) ×
    FieldedCheckerboardStep)
    (BlackLeafReplayCutData Kind a w cols)
    (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) (blackLeafReplayOwnerTapeBits kindBits))
      fieldedCheckerboardStepBits) (blackLeafReplayCutDataBits kindBits))

local notation "Issued" => prodBitEncoding OwnerBits (MoveBits)
local notation "ChoiceContext" => prodBitEncoding (prodBitEncoding (MoveBits) OwnerBits) Paid
local notation "Ready" => prodBitEncoding OwnerBits (prodBitEncoding Paid (MoveBits))

variable (select : Program (((CheckerboardReplayState G k × BlackLeafReplayOwnerTape Kind a w cols) ×
      FieldedCheckerboardStep) × BlackLeafOwnerQuery Kind a w cols) (Option (BlackLeafNumberedTip × ℕ))
    (prodBitEncoding (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k)
        (blackLeafReplayOwnerTapeBits kindBits))
      fieldedCheckerboardStepBits) (blackLeafOwnerQueryBits kindBits))
    (optionBitEncoding (prodBitEncoding blackLeafNumberedTipBits natBitEncoding)))

variable (kinds : Fin cols → Kind) (ports : Fin 2 ↪ Fin w) (positive : 0 < cols) (column : Fin cols)
  (close : Fin cols → DetachedNormRow Kind a w cols) (fallback : NativeNormOperand Kind a w)
  (frame : Program (NativeNormOperand Kind a w) (RecordFrameCode d) (nativeNormOperandBits kindBits)
      (recordFrameCodeBits d))

attribute [local irreducible] blackLeafFrozenSewnOwnerProgram blackLeafDetachedChoiceProgram
  blackLeafMeasuredBaseFanLedgerProgram numberedDetachedOwnerRecordProgram

variable (left right : ScalarLedger G k) (menu : List (NativePassageFactors (ScalarLedger G k)))
  (turn : ScalarLedger G k →* ScalarLedger G k)

end SymPlGH.Record
