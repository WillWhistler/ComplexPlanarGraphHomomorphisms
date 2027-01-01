module

public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Core.Native.NativeWordCursorLocateCorrect
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Print binary letter counts from the original word instructions

At each address, read the original constructor and its prior
operand counts. Empty and named letter entries give zero and one.
Only a concatenation can increase the current binary length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev NativeWordAddressedCountProgram.N := natBitEncoding
open NativeWordAddressedCountProgram
abbrev NativeWordAddressedCountProgram.B := boolBitEncoding
abbrev NativeWordAddressedCountProgram.L := listBitEncoding N
abbrev NativeWordAddressedCountProgram.Name := optionBitEncoding (prodBitEncoding N B)
abbrev NativeWordAddressedCountProgram.H := WordCursor.cursorRowBits
abbrev NativeWordAddressedCountProgram.R := addressedWordRowBits
abbrev NativeWordAddressedCountProgram.I := prodBitEncoding L R

def countStep (state : List ℕ) (row : AddressedWordRow) : List ℕ :=
  state ++ [if row.2.1 then
    if row.2.2.1 then state[row.2.2.2.1]?.getD 0
    else state[row.2.2.2.1]?.getD 0+state[row.2.2.2.2]?.getD 0
  else if row.1.isSome then 1 else 0]

def countStepProgram : Program (List ℕ × AddressedWordRow) (List ℕ) I L := by
  let stored := projectFirst L R
  let row := projectSecond L R
  let letter := optionIsSome (prodBitEncoding N B) |>.comp ((projectFirst Name H).comp row)
  let constructor := (projectSecond Name H).comp row
  let operation := (projectFirst B (prodBitEncoding B (prodBitEncoding N N))).comp constructor
  let args := (projectSecond B (prodBitEncoding B (prodBitEncoding N N))).comp constructor
  let dual := (projectFirst B (prodBitEncoding N N)).comp args
  let refs := (projectSecond B (prodBitEncoding N N)).comp args
  let first := (projectFirst N N).comp refs
  let second := (projectSecond N N).comp refs
  let read := selectFramedListGetD N 0
  let left := read.comp (first.fanout stored)
  let right := read.comp (second.fanout stored)
  let joined := add.comp (left.fanout right)
  let unaryOrBinary := (selectByBool N).comp (dual.fanout (left.fanout joined))
  let leaf := (selectByBool N).comp (letter.fanout ((constant I N 1).fanout (constant I N 0)))
  let value := (selectByBool N).comp (operation.fanout (unaryOrBinary.fanout leaf))
  exact ((appendSingletonFramedList N).comp (stored.fanout value)).transport
    (fun input => countStep input.1 input.2) (by rintro ⟨state,row⟩; rfl)

@[simp] theorem countStepProgram_run (state : List ℕ) (row : AddressedWordRow) :
    countStepProgram.run (state,row) = countStep state row := rfl

private theorem count_under {state : List ℕ} {limit : ℕ} (valid : ∀ a ∈ state, a < 2^limit)
    (i : ℕ) : state[i]?.getD 0 < 2^limit := by
  cases read : state[i]? with
  | none => simpa only [Option.getD_none] using (Nat.pow_pos (by decide : 0 < (2 : ℕ)) : 0 < 2^limit)
  | some n => exact valid n (List.mem_of_getElem? read)

private theorem countFold_bounds (state : List ℕ) (edits : List AddressedWordRow) (limit : ℕ)
    (valid : ∀ a ∈ state, a < 2^limit) :
    let out := edits.foldl countStep state
    out.length = state.length+edits.length ∧ ∀ a ∈ out, a < 2^(limit+edits.length) := by
  induction edits generalizing state limit with
  | nil => exact ⟨by simp,by simpa only [List.foldl_nil,List.length_nil,Nat.add_zero] using valid⟩
  | cons row edits ih =>
    have grows (a : ℕ) (ha : a ∈ countStep state row) : a < 2^(limit+1) := by
      have left := count_under valid row.2.2.2.1
      have right := count_under valid row.2.2.2.2
      have positive : 0 < (2 : ℕ)^limit := Nat.pow_pos (by decide)
      rw [Nat.pow_succ,Nat.mul_two]
      rw [countStep,List.mem_append,List.mem_singleton] at ha
      rcases ha with known | recorded
      · have small := valid a known
        omega
      · rw [recorded]
        split_ifs <;> omega
    obtain ⟨length,range⟩ := ih (countStep state row) (limit+1) grows
    dsimp only [List.foldl_cons,List.length_cons]
    constructor
    · have step : (countStep state row).length = state.length+1 := by simp [countStep]
      omega
    · rwa [show limit+(edits.length+1) = limit+1+edits.length by omega]

theorem count_envelope : IntermediateStateSizeBound L R countStepProgram.run (monomialMajorant 6 2) := by
  intro state edits consumed remaining split
  let size := (inputEncoding L R).size (state,edits)
  have sizeRead : size = 2*L.size state+1+(listBitEncoding R).size edits := prodBitEncoding_size _ _ _
  have start : L.size state ≤ size := by omega
  have initial : ∀ a ∈ state, a < 2^size := by
    intro a inState
    apply Nat.size_le.mp
    rw [← natBitEncoding_size_eq_natSize]
    exact (bitEncoding_size_le_listBitEncoding_size_of_mem N state a inState).trans start
  have steps : consumed.length ≤ size := by
    have lengthPaid := length_le_listBitEncodingSize R edits
    have prefixLength : consumed.length ≤ edits.length := by rw [split,List.length_append]; exact Nat.le_add_right _ _
    exact prefixLength.trans (lengthPaid.trans (by omega))
  let out := consumed.foldl countStep state
  obtain ⟨length,range⟩ := countFold_bounds state consumed size initial
  have stateLength : state.length ≤ L.size state := length_le_listBitEncodingSize N state
  have rowCount : out.length ≤ 2*size := by change out.length = _ at length; omega
  have rowBits (a : ℕ) (ha : a ∈ out) : N.size a ≤ 2*size := by
    have below := Nat.size_le.mpr (range a ha)
    rw [natBitEncoding_size_eq_natSize]
    omega
  have total := listBitEncoding_size_le N out (2*size) rowBits
  simp only [monomialMajorant_eval,stateAfter,countStepProgram_run]
  change L.size out ≤ 6*(size+1)^2
  apply total.trans
  have mulBound := Nat.mul_le_mul_right (2*size+1) rowCount
  nlinarith

/-- Print that count at every original address. The intermediate
tape has at most one binary count per constructor read. -/
def addressedWordCountProgram : Program AddressedWord (List ℕ) addressedWordBits L :=
  let source := Program.identity addressedWordBits
  (threadedListFold L R countStepProgram 6 2 count_envelope).comp
    ((constant addressedWordBits L []).fanout source)

end SymPlGH.NativeOwner
