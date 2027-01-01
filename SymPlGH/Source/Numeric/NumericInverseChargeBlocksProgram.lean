module

public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-paid inverse symbolic charge blocks

An inverse block reverses one positive charge word and marks every
letter as inverse. A row of child identifiers gathers their words
from a retained numeric table, constructs the inverse blocks in the
supplied order, and concatenates them. The entire operation is a
standard-TM2 program on framed source lists.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericInverseChargeBlocksProgram.N := natBitEncoding
open NumericInverseChargeBlocksProgram
abbrev NumericInverseChargeBlocksProgram.B := boolBitEncoding
abbrev NumericInverseChargeBlocksProgram.LN := listBitEncoding N
abbrev NumericInverseChargeBlocksProgram.LLN := listBitEncoding LN
abbrev NumericInverseChargeBlocksProgram.Pair := prodBitEncoding N B
abbrev NumericInverseChargeBlocksProgram.LP := listBitEncoding Pair

/-- Reverse a numeric charge word and mark its letters as inverse. -/
noncomputable def numericInversePositiveChargeWordProgram :
    Program (List ℕ) (List (ℕ × Bool)) LN LP :=
  (mapFramedList
    ((Program.identity N).fanout (constant N B true))).comp
      (reverseFramedList N)

/-- Running `numericInversePositiveChargeWordProgram` on `word` returns `word.reverse.map fun
    letter => (letter, true)`. -/
@[simp] theorem numericInversePositiveChargeWordProgram_run
    (word : List ℕ) :
    numericInversePositiveChargeWordProgram.run word =
      word.reverse.map fun letter => (letter, true) := by
  simp [numericInversePositiveChargeWordProgram]

/-- Substitute a sequence of child identifiers by their inverse
positive charge words from one retained numeric word table. -/
noncomputable def numericInverseChargeBlocksProgram :
    Program (List (List ℕ) × List ℕ) (List (ℕ × Bool))
      (prodBitEncoding LLN LN) LP :=
  (flattenFramedList Pair).comp
    ((mapFramedList numericInversePositiveChargeWordProgram).comp
      (gatherFramedList LN []))

/-- The inverse charge blocks list each child's reversed word with inverted letters. -/
@[simp] theorem numericInverseChargeBlocksProgram_run
    (table : List (List ℕ)) (children : List ℕ) :
    numericInverseChargeBlocksProgram.run (table, children) =
      children.flatMap fun child =>
        (table.getD child []).reverse.map
          (fun letter => (letter, true)) := by
  simp only [numericInverseChargeBlocksProgram,
    Program.comp_run, mapFramedList_run,
    gatherFramedList_run, flattenFramedList_run,
    List.flatMap_def]
  apply congrArg List.flatten
  rw [List.map_map]
  apply List.map_congr_left
  intro child _
  exact numericInversePositiveChargeWordProgram_run
    (table.getD child [])

end SymPlGH.Source
