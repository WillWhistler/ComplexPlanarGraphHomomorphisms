module

public import SymPlGH.Problem.Counting.CountingPathInput
public import SymPlGH.Complexity.Structured.BitListFrame
public import SymPlGH.Complexity.Structured.BitListUnframe
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.TM2.CanonicalNatural

/-!
# Reading the block values of a raw bit word in polynomial time

The block values of width `b` of a framed bit word are a structured program (`blockValuesProgram`): repeat the width
once per bit, split the word by these lengths and read each block as a little-endian natural. The fields of an input
word (`inputFieldsProgram`) and the block values of a witness word of a fixed width (`witnessValuesProgram`) follow
from raw bit words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.CountingEvaluation

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The little-endian value of a framed bit word. -/
def framedValueProgram : Program (List Bool) ℕ (listBitEncoding boolBitEncoding) natBitEncoding :=
  TM2CanonicalNatural.valueProgram.comp unframeBoolList

@[simp] theorem framedValueProgram_run (bits : List Bool) : framedValueProgram.run bits = littleEndianValue bits :=
  rfl

theorem flatten_replicate_singleton {α : Type} (k : ℕ) (a : α) :
    (List.replicate k [a]).flatten = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- **The block values of width `b` of a framed bit word.** -/
def blockValuesProgram :
    Program (ℕ × List Bool) (List ℕ)
      (prodBitEncoding natBitEncoding (listBitEncoding boolBitEncoding)) (listBitEncoding natBitEncoding) :=
  let I := prodBitEncoding natBitEncoding (listBitEncoding boolBitEncoding)
  let width : Program (ℕ × List Bool) (List ℕ) I (listBitEncoding natBitEncoding) :=
    (singletonFramedList natBitEncoding).comp (projectFirst natBitEncoding (listBitEncoding boolBitEncoding))
  let count : Program (ℕ × List Bool) ℕ I unaryNatBitEncoding :=
    (framedListLengthUnary boolBitEncoding).comp (projectSecond natBitEncoding (listBitEncoding boolBitEncoding))
  let lengths : Program (ℕ × List Bool) (List ℕ) I (listBitEncoding natBitEncoding) :=
    (repeatFramedListByUnary natBitEncoding).comp (width.fanout count)
  let pieces : Program (ℕ × List Bool) (List (List Bool)) I (listBitEncoding (listBitEncoding boolBitEncoding)) :=
    (splitLengthsFramedList boolBitEncoding).comp
      (lengths.fanout (projectSecond natBitEncoding (listBitEncoding boolBitEncoding)))
  ((mapFramedList framedValueProgram).comp pieces).transport (fun input => blockValues input.1 input.2) (by
    intro input
    simp only [pieces, lengths, width, count, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, singletonFramedList_run, framedListLengthUnary_run, repeatFramedListByUnary_run,
      splitLengthsFramedList_run, mapFramedList_run, flatten_replicate_singleton, blockValues, blocks]
    rfl)

@[simp] theorem blockValuesProgram_run (b : ℕ) (xs : List Bool) :
    blockValuesProgram.run (b, xs) = blockValues b xs :=
  rfl

/-- **The fields of an input word**, from the raw word. -/
def inputFieldsProgram : Program (List Bool) (List ℕ) bitstringEncoding (listBitEncoding natBitEncoding) :=
  let framed := frameBoolList
  let width : Program (List Bool) ℕ bitstringEncoding natBitEncoding :=
    (firstIndexFramedList boolBitEncoding).comp ((constant bitstringEncoding boolBitEncoding false).fanout framed)
  let body : Program (List Bool) (List Bool) bitstringEncoding (listBitEncoding boolBitEncoding) :=
    (dropVariableFramedList boolBitEncoding).comp (((successor).comp width).fanout framed)
  (blockValuesProgram.comp (width.fanout body)).transport inputFields (by
    intro x
    simp only [body, width, framed, Program.comp_run, Program.fanout_run, firstIndexFramedList_run, constant_run,
      successor_run, frameBoolList_run, dropVariableFramedList_run, inputFields, blockValuesProgram_run])

@[simp] theorem inputFieldsProgram_run (x : List Bool) : inputFieldsProgram.run x = inputFields x :=
  rfl

/-- **The block values of width `c` of a raw witness word.** -/
def witnessValuesProgram (c : ℕ) :
    Program (List Bool) (List ℕ) bitstringEncoding (listBitEncoding natBitEncoding) :=
  (blockValuesProgram.comp ((constant bitstringEncoding natBitEncoding c).fanout frameBoolList)).transport
    (blockValues c) (by intro w; simp [constant_run])

@[simp] theorem witnessValuesProgram_run (c : ℕ) (w : List Bool) :
    (witnessValuesProgram c).run w = blockValues c w :=
  rfl

end SymPlGH.GHStatement.CountingEvaluation
