module

public import SymPlGH.Source.CyclicPortShift
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Numeric cyclic cuts of a port row

The row length and starting port determine the two changes of
numbering. The same arithmetic works on framed natural indices,
with correctness on positions in the given row.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

abbrev NumericChordCutProgram.N := natBitEncoding
open NumericChordCutProgram
abbrev NumericChordCutProgram.NN := prodBitEncoding N N
abbrev NumericChordCutProgram.CutBits := prodBitEncoding N NN

/-- Read the position of an original port in the new cyclic cut. -/
noncomputable def numericPortIntoCutProgram : Program (ℕ × (ℕ × ℕ)) ℕ CutBits N := by
  let width := projectFirst N NN
  let pair := projectSecond N NN
  let cut := (projectFirst N N).comp pair
  let index := (projectSecond N N).comp pair
  let tail := subtract.comp (width.fanout cut)
  let wraps := lessThan.comp (index.fanout cut)
  let wrapped := add.comp (tail.fanout index)
  let after := subtract.comp (index.fanout cut)
  exact (selectByBool N).comp (wraps.fanout (wrapped.fanout after))

/-- Running `numericPortIntoCutProgram` on `(width,(cut,index))` returns `if index < cut then width
    - cut + index else index - cut`. -/
@[simp] theorem numericPortIntoCutProgram_run (width cut index : ℕ) :
    numericPortIntoCutProgram.run (width,(cut,index)) =
      if index < cut then width - cut + index else index - cut := by
  simp [numericPortIntoCutProgram]

/-- Read a position in the new cut back in the original row. -/
noncomputable def numericPortFromCutProgram : Program (ℕ × (ℕ × ℕ)) ℕ CutBits N := by
  let width := projectFirst N NN
  let pair := projectSecond N NN
  let cut := (projectFirst N N).comp pair
  let index := (projectSecond N N).comp pair
  let tail := subtract.comp (width.fanout cut)
  let stays := lessThan.comp (index.fanout tail)
  let later := add.comp (cut.fanout index)
  let earlier := subtract.comp (index.fanout tail)
  exact (selectByBool N).comp (stays.fanout (later.fanout earlier))

/-- Running `numericPortFromCutProgram` on `(width,(cut,index))` returns `if index < width - cut
    then cut + index else index - (width - cut)`. -/
@[simp] theorem numericPortFromCutProgram_run (width cut index : ℕ) :
    numericPortFromCutProgram.run (width,(cut,index)) =
      if index < width - cut then cut + index else index - (width - cut) := by
  simp [numericPortFromCutProgram]

end SymPlGH.Source
