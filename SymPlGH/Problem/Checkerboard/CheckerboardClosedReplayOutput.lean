module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayClosedFold
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.SumTwoWay
public import SymPlGH.Complexity.Structured.OptionBindWithRetained
public import SymPlGH.Complexity.Structured.OptionMapWithRetained
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Recover the terminal recipe from the emitted replay state
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev CheckerboardClosedReplayOutput.Static := prodBitEncoding natBitEncoding natBitEncoding
open CheckerboardClosedReplayOutput
abbrev CheckerboardClosedReplayOutput.Words := checkerboardReplayWordsBits
abbrev CheckerboardClosedReplayOutput.Hosts := checkerboardReplayHostsBits
abbrev CheckerboardClosedReplayOutput.Carry := blackBigonStackFanCarryBits
abbrev CheckerboardClosedReplayOutput.Head := prodBitEncoding addressedWordBits (listBitEncoding natBitEncoding)
abbrev CheckerboardClosedReplayOutput.Tail := prodBitEncoding decoderStripPathsBits (listBitEncoding natBitEncoding)
abbrev CheckerboardClosedReplayOutput.Receipt := checkerboardReplayTerminalReceiptBits
abbrev Output_checkerboardClosedReplayOutput := prodBitEncoding addressedWordBits Receipt
local notation "State" => CheckerboardReplayState G k
local notation "StateBits" => checkerboardReplayStateBits G k
local notation "Payment" => checkerboardReplayPaymentBits G k
local notation "Payments" => listBitEncoding (Payment)
local notation "Dynamic" => prodBitEncoding Words (Payments)
local notation "Answer" => optionBitEncoding Output_checkerboardClosedReplayOutput

/-- Read the completion constructor of the actual last payment. -/
def checkerboardClosedReceipt (p : CheckerboardReplayPayment G k) : Option CheckerboardReplayTerminalReceipt :=
  match p with
  | .inr (.inr (.inr (.inl receipt))) => some receipt
  | _ => none

def checkerboardClosedReceiptProgram : Program (CheckerboardReplayPayment G k)
    (Option CheckerboardReplayTerminalReceipt) (Payment) (optionBitEncoding Receipt) :=
  let absent := optionBitEncoding Receipt
  let fold := twoWaySumProgram (optionSome Receipt)
    (constant (sumBitEncoding (blackBigonStackFanLedgersBits G k) checkerboardReplayOpenFoldReceiptBits) absent none)
  let fan := constant (blackBigonStackFanLedgersBits G k) absent none
  let leaf := constant (blackLeafReplayPaymentBits G k) absent none
  twoWaySumProgram fan (twoWaySumProgram leaf (twoWaySumProgram fan fold))

private theorem checkerboardClosedReceiptProgram_run (p : CheckerboardReplayPayment G k) :
    checkerboardClosedReceiptProgram.run p = checkerboardClosedReceipt p := by
  rcases p with _ | (_ | (_ | (_ | _))) <;> rfl

set_option maxRecDepth 2050 in
/-- Select the completed host and grouped rooted decoder handles
from the same final tape that owns their addresses. -/
def checkerboardClosedReplayOutputProgram : Program State (Option (AddressedWord × CheckerboardReplayTerminalReceipt))
    (StateBits) (Answer) := by
  let values := projectSecond Static (prodBitEncoding Hosts (Dynamic))
  let dynamic := (projectSecond Hosts (Dynamic)).comp values
  let words := (projectFirst Words (Payments)).comp dynamic
  let tape := (projectFirst addressedWordBits (listBitEncoding natBitEncoding)).comp
    ((projectFirst Head Tail).comp ((projectFirst Carry decoderStripPathsBits).comp words))
  let payments := (projectSecond Words (Payments)).comp dynamic
  let index := subtract.comp (((lengthFramedList (Payment)).comp payments).fanout
    (constant (StateBits) natBitEncoding 1))
  let last := (selectOptionalFramedList (Payment)).comp (index.fanout payments)
  let read := (bindOptionWithRetained
    ((checkerboardClosedReceiptProgram (G := G) (k := k)).comp (projectFirst (Payment) unitBitEncoding))
    (CheckerboardReplayPayment.closedFold (0,(0,0),[],[]))).comp
    (last.fanout (constant (StateBits) unitBitEncoding ()))
  let attached := (mapOptionWithRetained (swapProduct Receipt addressedWordBits) (0,(0,0),[],[])).comp
    (read.fanout tape)
  exact (mapOptionProgram (projectSecond Receipt Output_checkerboardClosedReplayOutput) ((0,(0,0),[],[]),([],0,(0,0),[],[]))).comp attached

set_option maxRecDepth 2050 in
/-- The closed replay output program recovers the terminal recipe from the emitted replay state. -/
theorem checkerboardClosedReplayOutputProgram_run (state : State) :
    (checkerboardClosedReplayOutputProgram (G := G) (k := k)).run state =
      ((state.payments.getLast?).bind checkerboardClosedReceipt).map (fun receipt => (state.words.1,receipt)) := by
  simp only [checkerboardClosedReplayOutputProgram, Program.comp_run, Program.fanout_run, projectSecond_run,
      projectFirst_run,
    bindOptionWithRetained_run,selectOptionalFramedList_run,subtract_run,lengthFramedList_run,
    List.getLast?_eq_getElem?,constant_run,checkerboardClosedReceiptProgram_run,
    mapOptionWithRetained_run,mapOptionProgram_run,Option.map_map,swapProduct_run]
  rfl

set_option maxRecDepth 2200 in
/-- The terminal evaluator reads the actual last closed fold's
receipt and tape, including its exact two grouped port names. -/
theorem checkerboardClosedReplayOutputProgram_afterClosedFold (old : State)
    (output : AddressedWord × CheckerboardReplayTerminalReceipt) :
    (checkerboardClosedReplayOutputProgram (G := G) (k := k)).run (old.afterClosedFold output) = some output := by
  rw [checkerboardClosedReplayOutputProgram_run]
  change (((old.payments ++ [CheckerboardReplayPayment.closedFold output.2]).getLast?).bind
    checkerboardClosedReceipt).map (fun receipt => (output.1,receipt)) = _
  have recent : (old.payments ++ [CheckerboardReplayPayment.closedFold output.2]).getLast? =
      some (CheckerboardReplayPayment.closedFold output.2) := by simp
  rw [recent]
  cases output
  rfl

end SymPlGH.Record
