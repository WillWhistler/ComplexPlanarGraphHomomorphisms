module

public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Source.Map.MapCanonicalOrbitAttachment
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic

/-!
# Costed cyclic offset from a row's first port

Given a nonempty duplicate-free row, a rotated tour contains its
first port at a position that determines the rotation offset. The
numeric machine scans the framed tour, subtracts that position from
the tour length, and reduces modulo the length.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

/-- Recover a bounded cyclic offset from the first port's position
inside the rotated tour. For an empty tour, the total function
returns zero. -/
def numericCyclicOffsetFromFirst
    (first : ℕ) (tour : List ℕ) : ℕ :=
  (tour.length - tour.idxOf first) % tour.length

abbrev NumericCyclicOffsetFromFirstProgram.N := natBitEncoding
open NumericCyclicOffsetFromFirstProgram
abbrev NumericCyclicOffsetFromFirstProgram.LN := listBitEncoding N
abbrev NumericCyclicOffsetFromFirstProgram.InputEncoding := prodBitEncoding N LN

/-- Standard TM2 for the first-port cyclic offset. The scan,
subtraction and division all carry polynomial-time certificates. -/
noncomputable def numericCyclicOffsetFromFirstProgram :
    Program (ℕ × List ℕ) ℕ InputEncoding N := by
  let tour : Program _ _ InputEncoding LN :=
    projectSecond N LN
  let index : Program _ _ InputEncoding N :=
    firstIndexFramedList N
  let length : Program _ _ InputEncoding N :=
    (lengthFramedList N).comp tour
  let complement : Program _ _ InputEncoding N :=
    subtract.comp (length.fanout index)
  let remainder : Program _ _ InputEncoding
      (prodBitEncoding N N) :=
    naturalDivMod.comp (complement.fanout length)
  exact (projectSecond N N).comp remainder

/-- Running `numericCyclicOffsetFromFirstProgram` on `(first, tour)` returns
    `numericCyclicOffsetFromFirst first tour`. -/
@[simp] theorem numericCyclicOffsetFromFirstProgram_run
    (first : ℕ) (tour : List ℕ) :
    numericCyclicOffsetFromFirstProgram.run (first, tour) =
      numericCyclicOffsetFromFirst first tour := by
  simp [numericCyclicOffsetFromFirstProgram,
    numericCyclicOffsetFromFirst]

end SymPlGH.Source
