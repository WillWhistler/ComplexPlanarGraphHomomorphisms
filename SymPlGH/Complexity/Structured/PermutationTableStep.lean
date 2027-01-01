module

public import SymPlGH.Complexity.Structured.PermutationTablePath
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# One source-paid permutation-table elimination step

This standard-TM2 program reads one supplied position, looks up its
current image in a framed table, emits the source-paid adjacent path,
swaps the two values throughout the table, and appends the path to an
accumulated word. The complete fold and its all-prefix size invariant
are built separately.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev PermutationTableStep.natListEncoding := listBitEncoding natBitEncoding
open PermutationTableStep
abbrev PermutationTableStep.tableWordStateEncoding :=
  prodBitEncoding natListEncoding natListEncoding
abbrev eliminationInputEncoding :=
  prodBitEncoding tableWordStateEncoding natBitEncoding
abbrev PermutationTableStep.endpointEncoding :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- Replace every occurrence of `first` by `second` and conversely in a
framed list. This is the exact output-value update for left multiplication
by one transposition. -/
noncomputable def swapTableValues :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      (prodBitEncoding endpointEncoding natListEncoding)
      natListEncoding := by
  let clientInputEncoding :=
    prodBitEncoding endpointEncoding natBitEncoding
  let endpoints :=
    projectFirst endpointEncoding natBitEncoding
  let entry :=
    projectSecond endpointEncoding natBitEncoding
  let first :=
    (projectFirst natBitEncoding natBitEncoding).comp endpoints
  let second :=
    (projectSecond natBitEncoding natBitEncoding).comp endpoints
  let equalsFirst := equal.comp (entry.fanout first)
  let equalsSecond := equal.comp (entry.fanout second)
  let replaceSecond := (selectByBool natBitEncoding).comp
    (equalsSecond.fanout (first.fanout entry))
  let client := (selectByBool natBitEncoding).comp
    (equalsFirst.fanout (second.fanout replaceSecond))
  exact retainedWordRow client

/-- The program exchanges the two values wherever they occur in the table. -/
@[simp] theorem swapTableValues_run
    (first second : ℕ) (table : List ℕ) :
    swapTableValues.run ((first, second), table) =
      table.map fun value =>
        if value = first then second
        else if value = second then first else value := by
  simp [swapTableValues]

/-- One complete table-elimination step with an explicit standard TM2.
The input index can be out of range; lookup then defaults to zero, so the
machine remains total on malformed inputs. -/
noncomputable def permutationTableEliminationStep :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ × List ℕ)
      eliminationInputEncoding tableWordStateEncoding := by
  let state :=
    projectFirst tableWordStateEncoding natBitEncoding
  let position :=
    projectSecond tableWordStateEncoding natBitEncoding
  let table :=
    (projectFirst natListEncoding natListEncoding).comp state
  let word :=
    (projectSecond natListEncoding natListEncoding).comp state
  let image :=
    (selectFramedListGetD natBitEncoding 0).comp
      (position.fanout table)
  let endpoints := position.fanout image
  let path := tableTranspositionPath.comp
    (endpoints.fanout table)
  let updatedTable := swapTableValues.comp
    (endpoints.fanout table)
  let updatedWord := (appendFramedList natBitEncoding).comp
    (word.fanout path)
  exact updatedTable.fanout updatedWord

/-- One elimination step reads the image of the position, appends the adjacent path to the word and
    swaps the two values in the table. -/
@[simp] theorem permutationTableEliminationStep_run
    (table word : List ℕ) (position : ℕ) :
    permutationTableEliminationStep.run ((table, word), position) =
      let image := table[position]?.getD 0
      (table.map fun value =>
          if value = position then image
          else if value = image then position else value,
        word ++ tableTranspositionPath.run
          ((position, image), table)) := by
  simp [permutationTableEliminationStep]

end SymPlGH.Complexity.Structured
