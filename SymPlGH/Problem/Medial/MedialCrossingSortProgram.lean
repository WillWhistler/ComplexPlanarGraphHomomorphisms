module

public import SymPlGH.Problem.Medial.MedialCrossingSiteCorrect
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting
public import Mathlib.Data.Sym.Sym2.Order

/-!
# Canonical numeric names for unordered crossing pairs

Sorting the two strand roots makes their order at a physical site
irrelevant. The standard TM2 program compares the two binary numbers
and swaps them when necessary. Its equality relation is exactly
equality of the corresponding unordered pairs.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Complexity.Structured

abbrev MedialCrossingSortProgram.N := SymPlGH.natBitEncoding
open MedialCrossingSortProgram
abbrev MedialCrossingSortProgram.NN := SymPlGH.prodBitEncoding N N

/-- Increasing ordered representative of one unordered numeric pair. -/
def sortNumericPair (pair : ℕ × ℕ) : ℕ × ℕ :=
  if pair.2 < pair.1 then (pair.2, pair.1) else pair

/-- A fixed-comparison standard TM2 program for pair sorting. -/
noncomputable def sortNumericPairProgram :
    Program (ℕ × ℕ) (ℕ × ℕ) NN NN :=
  ((selectByBool NN).comp
    ((lessThan.comp (swapProduct N N)).fanout
      ((swapProduct N N).fanout
        (Program.identity NN)))).transport
      sortNumericPair (by
        rintro ⟨first, second⟩
        simp [sortNumericPair])

/-- Running `sortNumericPairProgram` on `pair` returns `sortNumericPair pair`. -/
@[simp] theorem sortNumericPairProgram_run
    (pair : ℕ × ℕ) :
    sortNumericPairProgram.run pair = sortNumericPair pair := rfl

end SymPlGH.Medial
