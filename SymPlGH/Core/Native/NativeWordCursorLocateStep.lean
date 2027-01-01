module

public import SymPlGH.Core.Native.NativeWordLocatedCut
public import SymPlGH.Core.Native.NativeWordCursorScanStepProgram

/-!
# Locate the next operand of an original word cut

The source contains the counted constructor rows. The search reads
the current and left operand lengths and records one descent. A
dual changes the offset and keeps its original operand address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner.WordCursor

open SymPlGH.Complexity.Structured

/-- The original operand rows and the corresponding binary lengths. -/
abbrev LocateRows := List CursorRow × List ℕ

/-- Keep the original table, the current address and offset, and
the reverse of the path already traversed. -/
abbrev LocateState := LocateRows × (ℕ × (ℕ × List Bool))

local notation "N" => natBitEncoding
local notation "B" => boolBitEncoding
local notation "C" => listBitEncoding cursorRowBits
local notation "L" => listBitEncoding N
local notation "D" => listBitEncoding B
local notation "T" => prodBitEncoding C L
local notation "S" => prodBitEncoding N (prodBitEncoding N D)

/-- The bit encoding of locate states. -/
abbrev locateBits : BitEncoding LocateState := prodBitEncoding T S

/-- One indexed step stops at a genuine word boundary. Any
other position is read in the addressed child. -/
def locateStep (state : LocateState) : LocateState :=
  let rows := state.1
  let (address,offset,seen) := state.2
  let row := rows.1[address]?.getD (false,false,0,0)
  if offset = 0 then state
  else if offset = rows.2[address]?.getD 0 then state
  else if row.1 then
    let first := row.2.2.1
    let left := rows.2[first]?.getD 0
    if row.2.1 then (rows,first,left-offset,false::seen)
    else if left < offset then (rows,row.2.2.2,offset-left,true::seen)
    else (rows,first,offset,false::seen)
  else state

local notation "I" => prodBitEncoding locateBits unitBitEncoding

/-- Addressed lookup, comparison and subtraction are all binary.
The step never materializes the carrier at any node. -/
def locateStepProgram : Program (LocateState × Unit) LocateState I locateBits := by
  let state := projectFirst locateBits unitBitEncoding
  let tables := (projectFirst T S).comp state
  let nodes := (projectFirst C L).comp tables
  let counts := (projectSecond C L).comp tables
  let rest := (projectSecond T S).comp state
  let address := (projectFirst N (prodBitEncoding N D)).comp rest
  let status := (projectSecond N (prodBitEncoding N D)).comp rest
  let offset := (projectFirst N D).comp status
  let path := (projectSecond N D).comp status
  let read := (selectFramedListGetD cursorRowBits (false,false,0,0)).comp (address.fanout nodes)
  let tag := (projectFirst B (prodBitEncoding B (prodBitEncoding N N))).comp read
  let body := (projectSecond B (prodBitEncoding B (prodBitEncoding N N))).comp read
  let isDual := (projectFirst B (prodBitEncoding N N)).comp body
  let operands := (projectSecond B (prodBitEncoding N N)).comp body
  let first := (projectFirst N N).comp operands
  let second := (projectSecond N N).comp operands
  let width := selectFramedListGetD N 0
  let total := width.comp (address.fanout counts)
  let left := width.comp (first.fanout counts)
  let zero := constant I N 0
  let start := equal.comp (offset.fanout zero)
  let finish := equal.comp (offset.fanout total)
  let pastLeft := lessThan.comp (left.fanout offset)
  let yes := constant I B true
  let no := constant I B false
  let backward := (consFramedList B).comp (no.fanout path)
  let forward := (consFramedList B).comp (yes.fanout path)
  let dropLeft := subtract.comp (offset.fanout left)
  let turn := subtract.comp (left.fanout offset)
  let onLeft := first.fanout (offset.fanout backward)
  let onRight := second.fanout (dropLeft.fanout forward)
  let onDual := first.fanout (turn.fanout backward)
  let cat := (selectByBool S).comp (pastLeft.fanout (onRight.fanout onLeft))
  let child := (selectByBool S).comp (isDual.fanout (onDual.fanout cat))
  let operator := (selectByBool locateBits).comp (tag.fanout ((tables.fanout child).fanout state))
  let interior := (selectByBool locateBits).comp (finish.fanout (state.fanout operator))
  exact ((selectByBool locateBits).comp (start.fanout (state.fanout interior))).transport
    (fun a => locateStep a.1) (by
      rintro ⟨⟨⟨operators,widths⟩,index,d,saved⟩,⟨⟩⟩
      let op := operators[index]?.getD (false,false,0,0)
      let width := widths[op.2.2.1]?.getD 0
      let original : LocateState := ((operators,widths),index,d,saved)
      change (if decide (d = 0) then original
        else if decide (d = widths[index]?.getD 0) then original
        else if op.1 then
          ((operators,widths),if op.2.1 then (op.2.2.1,width-d,false::saved)
          else if decide (width < d) then (op.2.2.2,d-width,true::saved)
          else (op.2.2.1,d,false::saved))
        else original) = locateStep original
      simp only [decide_eq_true_eq,locateStep,original,op,width]
      repeat' first | rfl | split)

/-- The locate step program computes one locate step. -/
@[simp] theorem locateStepProgram_run (state : LocateState) (j : Unit) :
    locateStepProgram.run (state,j) = locateStep state := rfl

end SymPlGH.NativeOwner.WordCursor
