module

public import SymPlGH.Core.Native.NativeWordCursorReplay
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.SumInject

/-!
# Costed replay of one word-cursor step

The machine carries a binary next-free address, the two piece
addresses and the fresh instructions. Each step reads a fixed
opcode and emits a bounded number of node instructions.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.WordCursor

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NativeWordCursorStepProgram.N := natBitEncoding
open NativeWordCursorStepProgram
abbrev NativeWordCursorStepProgram.B := boolBitEncoding
abbrev NativeWordCursorStepProgram.Pair := prodBitEncoding N N

/-- The bit encoding of replay frames. -/
def frameBits : BitEncoding Frame := prodBitEncoding boolBitEncoding
  (prodBitEncoding boolBitEncoding natBitEncoding)

/-- The bit encoding of new-node records. -/
def newNodeBits : BitEncoding NewNode :=
  sumBitEncoding (prodBitEncoding natBitEncoding natBitEncoding) natBitEncoding

/-- The bit encoding of replay states. -/
def replayBits : BitEncoding Replay :=
  prodBitEncoding natBitEncoding
    (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding) (listBitEncoding newNodeBits))

local notation "L" => listBitEncoding newNodeBits
local notation "S" => replayBits
local notation "E" => frameBits
local notation "I" => prodBitEncoding S E

/-- One literal cursor instruction has a standard polynomial-time
machine over the binary addresses. -/
noncomputable def replayStepProgram : Program (Replay × Frame) Replay I S := by
  let st := projectFirst S E
  let tag := projectSecond S E
  let next := (projectFirst N (prodBitEncoding Pair L)).comp st
  let pair := (projectSecond N (prodBitEncoding Pair L)).comp st
  let left := (projectFirst N N).comp ((projectFirst Pair L).comp pair)
  let right := (projectSecond N N).comp ((projectFirst Pair L).comp pair)
  let written := (projectSecond Pair L).comp pair
  let dual := (projectFirst B (prodBitEncoding B N)).comp tag
  let side := (projectFirst B N).comp ((projectSecond B (prodBitEncoding B N)).comp tag)
  let sibling := (projectSecond B N).comp ((projectSecond B (prodBitEncoding B N)).comp tag)
  let newIndex := successor.comp next
  let leftCat := (sumInl Pair N).comp (sibling.fanout left)
  let rightCat := (sumInl Pair N).comp (right.fanout sibling)
  let leftDual := (sumInr Pair N).comp right
  let rightDual := (sumInr Pair N).comp left
  let leftAdded := (singletonFramedList newNodeBits).comp leftCat
  let rightAdded := (singletonFramedList newNodeBits).comp rightCat
  let dualAdded := (consFramedList newNodeBits).comp (leftDual.fanout
    ((singletonFramedList newNodeBits).comp rightDual))
  let append := appendFramedList newNodeBits
  let onLeft := newIndex.fanout ((next.fanout right).fanout (append.comp (written.fanout leftAdded)))
  let onRight := newIndex.fanout ((left.fanout next).fanout (append.comp (written.fanout rightAdded)))
  let onDual := (successor.comp newIndex).fanout
    ((next.fanout newIndex).fanout (append.comp (written.fanout dualAdded)))
  let onCat := (selectByBool S).comp (side.fanout (onLeft.fanout onRight))
  exact ((selectByBool S).comp (dual.fanout (onDual.fanout onCat))).transport
    (fun input => replayStep input.1 input.2) (by
      rintro ⟨⟨next,⟨left,right⟩,written⟩,⟨dual,⟨side,sibling⟩⟩⟩
      cases dual <;> cases side <;> rfl)

/-- The replay step program computes one replay step. -/
@[simp]
theorem replayStepProgram_run (state : Replay) (frame : Frame) :
    replayStepProgram.run (state, frame) = replayStep state frame := rfl

end SymPlGH.NativeOwner.WordCursor
