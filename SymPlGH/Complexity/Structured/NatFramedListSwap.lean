module

public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid swap of two entries in a framed natural list

The two old entries are read before one indexed scan emits the
swapped list. This keeps the exact row-label update available as a
structured program.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev NatFramedListSwap.N := natBitEncoding
open NatFramedListSwap
abbrev NatFramedListSwap.NL := listBitEncoding N
abbrev NatFramedListSwap.Pair := prodBitEncoding N N
abbrev NatFramedListSwap.Retained := prodBitEncoding Pair Pair
abbrev NatFramedListSwap.Indexed := prodBitEncoding N N
abbrev NatFramedListSwap.CellInput := prodBitEncoding Retained Indexed
abbrev NatFramedListSwap.Input := prodBitEncoding Pair NL

/-- Emit the opposite selected entry at either swapped position. -/
noncomputable def swapNatFramedListCell :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
      ℕ CellInput N := by
  let retained := projectFirst Retained Indexed
  let indexed := projectSecond Retained Indexed
  let indices := (projectFirst Pair Pair).comp retained
  let values := (projectSecond Pair Pair).comp retained
  let firstIndex := (projectFirst N N).comp indices
  let secondIndex := (projectSecond N N).comp indices
  let firstValue := (projectFirst N N).comp values
  let secondValue := (projectSecond N N).comp values
  let index := (projectFirst N N).comp indexed
  let current := (projectSecond N N).comp indexed
  let isFirst := equal.comp (index.fanout firstIndex)
  let isSecond := equal.comp (index.fanout secondIndex)
  let afterSecond := (selectByBool N).comp
    (isSecond.fanout (firstValue.fanout current))
  exact (selectByBool N).comp
    (isFirst.fanout (secondValue.fanout afterSecond))

/-- The cell program returns the swapped value at the two positions and the current value
    elsewhere. -/
@[simp] theorem swapNatFramedListCell_run
    (first second firstValue secondValue index current : ℕ) :
    swapNatFramedListCell.run
        (((first, second), (firstValue, secondValue)),
          (index, current)) =
      if index = first then secondValue
      else if index = second then firstValue
      else current := by
  simp [swapNatFramedListCell]

/-- Swap two positions of a physically framed natural list. Out-of-range
reads default to zero and out-of-range positions have no effect. -/
noncomputable def swapNatFramedList :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      Input NL := by
  let indices := projectFirst Pair NL
  let labels := projectSecond Pair NL
  let first := (projectFirst N N).comp indices
  let second := (projectSecond N N).comp indices
  let firstValue := (selectFramedListGetD N 0).comp
    (first.fanout labels)
  let secondValue := (selectFramedListGetD N 0).comp
    (second.fanout labels)
  let retained := indices.fanout
    (firstValue.fanout secondValue)
  exact (indexedRetainedWordRow
    swapNatFramedListCell).comp
      (retained.fanout labels)

/-- The program swaps the entries at the two given positions of a natural list. -/
@[simp] theorem swapNatFramedList_run
    (first second : ℕ) (labels : List ℕ) :
    swapNatFramedList.run ((first, second), labels) =
      labels.mapIdx fun index current =>
        if index = first then labels[second]?.getD 0
        else if index = second then labels[first]?.getD 0
        else current := by
  simp [swapNatFramedList]

end SymPlGH.Complexity.Structured
