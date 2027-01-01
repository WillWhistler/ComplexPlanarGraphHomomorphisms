module

public import SymPlGH.Complexity.Structured.PermutationTableFold
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant

/-!
# Standard-TM2 adjacent words from framed natural tables

The word producer first indexes physical table frames, then threads the
source-paid elimination step through those positions. Its input and
output are both canonically framed binary-natural lists. The semantic
connection to valid variable-width permutation tables is proved in a
separate bridge.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev PermutationTableWordProgram.natListEncoding := listBitEncoding natBitEncoding
open PermutationTableWordProgram

/-- Enumerate exactly the physical table positions. -/
noncomputable def framedTablePositions :
    Program (List ℕ) (List ℕ)
      natListEncoding natListEncoding :=
  (mapFramedList
      (projectFirst natBitEncoding natBitEncoding)).comp
    (enumerateFramedList natBitEncoding)

/-- The program lists the positions of the table. -/
@[simp] theorem framedTablePositions_run
    (table : List ℕ) :
    framedTablePositions.run table = List.range table.length := by
  simp [framedTablePositions, List.mapIdx_eq_ofFn,
    List.ofFn_eq_map, List.map_coe_finRange_eq_range,
    Function.comp_def]

/-- A total standard-TM2 producer from one framed table of binary
naturals to its adjacent-swap word of binary-natural slot indices. -/
noncomputable def adjacentWordFromFramedTable :
    Program (List ℕ) (List ℕ)
      natListEncoding natListEncoding := by
  let initial :
      Program (List ℕ) (List ℕ × List ℕ)
        natListEncoding
        (prodBitEncoding natListEncoding natListEncoding) :=
    (Program.identity natListEncoding).fanout
      (constant natListEncoding natListEncoding ([] : List ℕ))
  let foldInput := initial.fanout framedTablePositions
  exact
    (projectSecond natListEncoding natListEncoding).comp
      (permutationTableEliminationFold.comp foldInput)

/-- The program returns the adjacent-transposition word produced by eliminating every position of
    the table in order. -/
@[simp] theorem adjacentWordFromFramedTable_run
    (table : List ℕ) :
    adjacentWordFromFramedTable.run table =
      (stateAfter permutationTableEliminationStep.run
        (table, []) (List.range table.length)).2 := by
  simp [adjacentWordFromFramedTable]

end SymPlGH.Complexity.Structured
