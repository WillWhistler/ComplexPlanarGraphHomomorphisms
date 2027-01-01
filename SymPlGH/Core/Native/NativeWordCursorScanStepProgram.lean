module

public import SymPlGH.Core.Native.NativeWordCursorScan
public import SymPlGH.Core.Native.NativeWordCursorStepProgram
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# One addressed word-cursor scan step

The scan uses the original binary-addressed instruction table. A
selected operand becomes the next address and the cursor tape gains
one ancestor frame.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.WordCursor

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NativeWordCursorScanStepProgram.N := natBitEncoding
open NativeWordCursorScanStepProgram
abbrev NativeWordCursorScanStepProgram.B := boolBitEncoding
abbrev NativeWordCursorScanStepProgram.P := prodBitEncoding N N
abbrev NativeWordCursorScanStepProgram.F := listBitEncoding frameBits
abbrev NativeWordCursorScanStepProgram.R := prodBitEncoding N F

/-- The bit encoding of cursor rows. -/
def cursorRowBits : BitEncoding CursorRow := prodBitEncoding B (prodBitEncoding B P)

/-- The bit encoding of scan states. -/
def scanBits : BitEncoding ScanState := prodBitEncoding (listBitEncoding cursorRowBits) R

local notation "L" => listBitEncoding cursorRowBits
local notation "S" => scanBits
local notation "I" => prodBitEncoding scanBits B

/-- An indexed read, a bounded number of projections and one framed
list insertion implement a scan step on the standard bit encoding. -/
noncomputable def scanStepProgram : Program (ScanState × Bool) ScanState I S := by
  let state := projectFirst S B
  let side := projectSecond S B
  let table := (projectFirst L R).comp state
  let rest := (projectSecond L R).comp state
  let address := (projectFirst N F).comp rest
  let saved := (projectSecond N F).comp rest
  let read := (selectFramedListGetD cursorRowBits (false,false,0,0)).comp (address.fanout table)
  let live := (projectFirst B (prodBitEncoding B P)).comp read
  let tags := (projectSecond B (prodBitEncoding B P)).comp read
  let isDual := (projectFirst B P).comp tags
  let operands := (projectSecond B P).comp tags
  let left := (projectFirst N N).comp operands
  let right := (projectSecond N N).comp operands
  let no := constant I B false
  let yes := constant I B true
  let dualFrame := constant I frameBits (true,false,0)
  let leftFrame := no.fanout (no.fanout right)
  let rightFrame := no.fanout (yes.fanout left)
  let append := consFramedList frameBits
  let descendLeft := left.fanout (append.comp (leftFrame.fanout saved))
  let descendRight := right.fanout (append.comp (rightFrame.fanout saved))
  let descendDual := left.fanout (append.comp (dualFrame.fanout saved))
  let onCat := (selectByBool R).comp (side.fanout (descendRight.fanout descendLeft))
  let onOperator := (selectByBool R).comp (isDual.fanout (descendDual.fanout onCat))
  exact ((selectByBool S).comp (live.fanout ((table.fanout onOperator).fanout state))).transport
    (fun input => scanStep input.1 input.2) (by
      rintro ⟨⟨rows, addr, history⟩, choice⟩
      let op := rows[addr]?.getD (false,false,0,0)
      have run : read.run ((rows,addr,history),choice) = op := rfl
      change (if (read.run ((rows,addr,history),choice)).1 then _ else (rows,addr,history)) =
        scanStep (rows,addr,history) choice
      have branch :
          onOperator.run ((rows,addr,history),choice) =
            if op.2.1 then (op.2.2.1, (true,false,0)::history)
            else if choice then (op.2.2.2, (false,true,op.2.2.1)::history)
            else (op.2.2.1, (false,false,op.2.2.2)::history) := rfl
      change (if (read.run ((rows,addr,history),choice)).1 then
          (rows, onOperator.run ((rows,addr,history),choice)) else (rows,addr,history)) = _
      rw [run, branch]
      unfold scanStep
      change _ = if op.1 then
        if op.2.1 then (rows, op.2.2.1, (true,false,0)::history)
        else if choice then (rows, op.2.2.2, (false,true,op.2.2.1)::history)
        else (rows, op.2.2.1, (false,false,op.2.2.2)::history)
        else (rows,addr,history)
      split
      · by_cases dual : op.2.1 = true
        · simp [dual]
        · by_cases right : choice = true <;> simp [dual, right]
      · rfl)

/-- The scan step program performs one cursor scan step. -/
@[simp]
theorem scanStepProgram_run (s : ScanState) (right : Bool) :
    scanStepProgram.run (s, right) = scanStep s right := rfl

end SymPlGH.NativeOwner.WordCursor
