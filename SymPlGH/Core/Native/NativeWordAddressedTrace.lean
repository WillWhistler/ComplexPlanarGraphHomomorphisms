module

public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Core.Native.NativeWordCutCompilerBound

/-!
# Read the marked word edits in their actual order

Each constructor adds one row. Each cut uses the current word
address and leaves its two results at the end of the step. The
next edit can refer to any address already written.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev NativeWordAddressedTrace.N := natBitEncoding
open NativeWordAddressedTrace
abbrev NativeWordAddressedTrace.B := boolBitEncoding
abbrev NativeWordAddressedTrace.Pair := prodBitEncoding N N

/-- An edit of an addressed word: a flag, a row and a cut. -/
abbrev AddressedWordEdit := Bool × AddressedWordRow × AddressedWordCut
/-- The bit encoding of edits. -/
abbrev addressedWordEditBits : BitEncoding AddressedWordEdit :=
  prodBitEncoding B (prodBitEncoding addressedWordRowBits addressedWordCutBits)

/-- The state of the edit trace: an addressed word and two counters. -/
abbrev AddressedWordState := AddressedWord × (ℕ × ℕ)
/-- The bit encoding of trace states. -/
abbrev addressedWordStateBits : BitEncoding AddressedWordState := prodBitEncoding addressedWordBits Pair

/-- The empty trace state. -/
abbrev AddressedWordState.empty : AddressedWordState := ([],0,0)

abbrev unusedRow : AddressedWordRow := (none,false,false,0,0)
abbrev unusedCut : AddressedWordCut := ((0,0,false),[])

/-- The printed cut opcode carries its original root, empty word
address and saved descent. Ordinary constructors carry a complete row. -/
def addressedWordEditProgram : Program (AddressedWordState × AddressedWordEdit) AddressedWordState
    (prodBitEncoding addressedWordStateBits addressedWordEditBits) addressedWordStateBits := by
  let commands := prodBitEncoding addressedWordRowBits addressedWordCutBits
  let edit := projectSecond addressedWordStateBits addressedWordEditBits
  let tag := (projectFirst B commands).comp edit
  let data := (projectSecond B commands).comp edit
  let row := (projectFirst addressedWordRowBits addressedWordCutBits).comp data
  let cut := (projectSecond addressedWordRowBits addressedWordCutBits).comp data
  let state := projectFirst addressedWordStateBits addressedWordEditBits
  let table := (projectFirst addressedWordBits Pair).comp state
  let onCut := addressedWordCutProgram.comp (table.fanout cut)
  let last := (lengthFramedList addressedWordRowBits).comp table
  let onAppend := ((appendFramedList addressedWordRowBits).comp
    (table.fanout ((singletonFramedList addressedWordRowBits).comp row))).fanout (last.fanout last)
  exact (selectByBool addressedWordStateBits).comp (tag.fanout (onCut.fanout onAppend))

/-- The edit program appends a row. -/
@[simp] theorem addressedWordEditProgram_append (state : AddressedWordState) (row : AddressedWordRow)
    (discard : AddressedWordCut) :
    addressedWordEditProgram.run (state,false,row,discard) =
      (state.1 ++ [row],state.1.length,state.1.length) := rfl

/-- The edit program cuts at the given position. -/
@[simp] theorem addressedWordEditProgram_cut (state : AddressedWordState) (cut : AddressedWordCut)
    (discard : AddressedWordRow) :
    addressedWordEditProgram.run (state,true,discard,cut) = addressedWordCutProgram.run (state.1,cut) := rfl

namespace WordDag.EditTrace

/-- Serialize the actual typed trace, using its original address at
each recursion step and one event for each marked cut. -/
def addressedEdits : {n born cuts : ℕ} → {d : WordDag ℕ n} →
    EditTrace ℕ d born cuts → List AddressedWordEdit
  | _, _, _, _, .empty => []
  | _, _, _, _, .append old node =>
    old.addressedEdits ++ [(false, (node.map Fin.val).addressedRow,unusedCut)]
  | _, _, _, _, .cut (i := i) old cursor stop _ _ =>
    old.addressedEdits ++ [(true, unusedRow, (i.val,stop.val,cursor.afterTip),cursor.descent)]

/-- An edit trace has `born + cuts` addressed edits. -/
@[simp] theorem addressedEdits_length {n born cuts : ℕ} {d : WordDag ℕ n}
    (trace : EditTrace ℕ d born cuts) : trace.addressedEdits.length = born + cuts := by
  induction trace with
  | empty => rfl
  | append old row ih => simp only [addressedEdits,List.length_append,List.length_singleton,ih]; omega
  | cut old cursor empty emptyRead emptyNode ih =>
    simp only [addressedEdits,List.length_append,List.length_singleton,ih,Nat.add_assoc]

end WordDag.EditTrace
end SymPlGH.NativeOwner
