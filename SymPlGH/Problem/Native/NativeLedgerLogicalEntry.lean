module

public import SymPlGH.Problem.Record.RecordOccurrenceLabels
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural

/-!
# Bind the native entry to the original occurrence chart

Replay the logical assignment at its physical positions before
reading the ledger. The logical arity check uses that same chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {d : ℕ} {Context Value : Type} (valueBits : BitEncoding Value)

/-- The bit encoding of `ℕ × List ℕ`. -/
abbrev nativeOccurrenceChartBits : BitEncoding (ℕ × List ℕ) :=
  prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

variable (bits : BitEncoding Context)
variable (chart : Program Context (ℕ × List ℕ) bits nativeOccurrenceChartBits)
variable (physical : Program (Context × List (Fin d)) (Option Value)
  (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) (optionBitEncoding valueBits))

/-- Read the coefficient on a logical assignment with the same reader
variable at every original occurrence in the printed chart. -/
def nativeLedgerLogicalEntryProgram (fallback : Fin d) :
    Program (Context × List (Fin d)) (Option Value)
      (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) (optionBitEncoding valueBits) := by
  let word := listBitEncoding (finBitEncoding d)
  let output := optionBitEncoding valueBits
  let source := projectFirst bits word
  let assignment := projectSecond bits word
  let metadata := chart.comp source
  let indices := (projectSecond natBitEncoding (listBitEncoding natBitEncoding)).comp metadata
  let expected := (projectFirst natBitEncoding (listBitEncoding natBitEncoding)).comp metadata
  let length := (lengthFramedList (finBitEncoding d)).comp assignment
  let replay := (replayOccurrenceLabelsProgram fallback).comp (assignment.fanout indices)
  let exactEntry := physical.comp (source.fanout replay)
  let valid := equal.comp (length.fanout expected)
  exact (selectByBool output).comp (valid.fanout
    (exactEntry.fanout (constant (prodBitEncoding bits word) output none)))

end SymPlGH.Record
