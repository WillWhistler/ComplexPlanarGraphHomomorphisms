module

public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.Natural
public import Mathlib.Tactic

/-!
# Source-paid fresh intervals for signed charge chains

For a framed packet of signed words, chain `i` receives one fresh
boundary variable per letter and one final boundary variable. The
start of the interval is computed by scanning only the physical
prefix of the packet. A binary index beyond the packet length does
not cause an unbounded loop.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericSignedChargeFreshOffsetProgram.N := natBitEncoding
open NumericSignedChargeFreshOffsetProgram
abbrev NumericSignedChargeFreshOffsetProgram.B := boolBitEncoding
abbrev NumericSignedChargeFreshOffsetProgram.L := prodBitEncoding N B
abbrev NumericSignedChargeFreshOffsetProgram.W := listBitEncoding L
abbrev NumericSignedChargeFreshOffsetProgram.WW := listBitEncoding W
abbrev NumericSignedChargeFreshOffsetProgram.Tail := prodBitEncoding N WW
abbrev NumericSignedChargeFreshOffsetProgram.I := prodBitEncoding N Tail
abbrev TotalInput := prodBitEncoding N WW

/-- The fresh-variable start for an indexed word in a framed packet. -/
noncomputable def numericSignedChargeFreshOffsetProgram :
    Program (ℕ × (ℕ × List (List (ℕ × Bool)))) ℕ I N := by
  let base : Program _ _ I N := projectFirst N Tail
  let pair : Program _ _ I Tail := projectSecond N Tail
  let index : Program _ _ I N :=
    (projectFirst N WW).comp pair
  let words : Program _ _ I WW :=
    (projectSecond N WW).comp pair
  let prefixWords : Program _ _ I WW :=
    (takeFramedList W).comp (index.fanout words)
  let width : Program _ _ W N :=
    successor.comp (lengthFramedList L)
  let lengths : Program _ _ I (listBitEncoding N) :=
    (mapFramedList width).comp prefixWords
  let total : Program _ _ I N :=
    naturalListSum.comp lengths
  exact add.comp (base.fanout total)

/-- The fresh offset program computes the first fresh vertex number after the earlier words. -/
@[simp] theorem numericSignedChargeFreshOffsetProgram_run
    (base index : ℕ) (words : List (List (ℕ × Bool))) :
    numericSignedChargeFreshOffsetProgram.run
      (base, (index, words)) =
        base + ((words.take index).map
          (fun word => word.length + 1)).sum := by
  simp [numericSignedChargeFreshOffsetProgram]
  rfl

theorem sum_take_mono
    (values : List ℕ) {first last : ℕ}
    (horder : first ≤ last) :
    (values.take first).sum ≤ (values.take last).sum := by
  obtain ⟨tail, hprefix⟩ :
      values.take first <+: values.take last :=
    List.take_isPrefix_take.mpr (Or.inl horder)
  rw [← hprefix, List.sum_append]
  omega

/-- The variable count after allocating every chain in the framed
packet. The packet length comes from physical frames. -/
noncomputable def numericSignedChargeTotalFreshProgram :
    Program (ℕ × List (List (ℕ × Bool))) ℕ TotalInput N := by
  let base : Program _ _ TotalInput N :=
    projectFirst N WW
  let words : Program _ _ TotalInput WW :=
    projectSecond N WW
  let count : Program _ _ TotalInput N :=
    (lengthFramedList W).comp words
  exact numericSignedChargeFreshOffsetProgram.comp
    (base.fanout (count.fanout words))

/-- The total fresh count is the base plus each word length plus one. -/
@[simp] theorem numericSignedChargeTotalFreshProgram_run
    (base : ℕ) (words : List (List (ℕ × Bool))) :
    numericSignedChargeTotalFreshProgram.run
      (base, words) =
        base + (words.map (fun word => word.length + 1)).sum := by
  simp [numericSignedChargeTotalFreshProgram,
    ← List.map_take]

end SymPlGH.Source
