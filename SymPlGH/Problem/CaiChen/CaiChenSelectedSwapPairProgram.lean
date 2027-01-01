module

public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapWordProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Full numeric pairs for the printed selected swap word

The frame writer consumes only left positions, while the transported
class-label oracle stores both positions of every swap. A costed
successor map turns each printed left index into its adjacent numeric
pair without changing the word order.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Markers_caiChenSelectedSwapPairProgram := listBitEncoding unitBitEncoding
abbrev Pair_caiChenSelectedSwapPairProgram :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- Write the numeric pair `(left,left+1)` in canonical binary
encodings. -/
noncomputable def numericAdjacentPairProgram :
    Program ℕ (ℕ × ℕ) natBitEncoding Pair_caiChenSelectedSwapPairProgram :=
  (Program.identity natBitEncoding).fanout successor

/-- The adjacent pair of `left` is `(left, left + 1)`. -/
@[simp] theorem numericAdjacentPairProgram_run (left : ℕ) :
    numericAdjacentPairProgram.run left =
      (left, left + 1) := by
  rfl

/-- Retain one adjacent pair per physical word entry. -/
noncomputable def numericAdjacentPairRowProgram :
    Program (List ℕ) (List (ℕ × ℕ))
      (listBitEncoding natBitEncoding)
      (listBitEncoding Pair_caiChenSelectedSwapPairProgram) :=
  mapFramedList numericAdjacentPairProgram

/-- The adjacent pair row lists the adjacent pair of each letter. -/
@[simp] theorem numericAdjacentPairRowProgram_run
    (word : List ℕ) :
    numericAdjacentPairRowProgram.run word =
      word.map fun left => (left, left + 1) := by
  simp [numericAdjacentPairRowProgram]

/-- The source-paid selected word with both numeric positions
printed in its oracle context order. -/
noncomputable def selectedSwapNumericPairsProgram :
    Program (List Unit × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding Markers_caiChenSelectedSwapPairProgram natBitEncoding)
      (listBitEncoding Pair_caiChenSelectedSwapPairProgram) :=
  numericAdjacentPairRowProgram.comp selectedSwapWordProgram

/-- The selected swap pairs are the adjacent pairs of the selected swap word. -/
@[simp] theorem selectedSwapNumericPairsProgram_run
    (markers : List Unit) (chosen : ℕ) :
    selectedSwapNumericPairsProgram.run (markers, chosen) =
      (selectedSwapWordProgram.run (markers, chosen)).map
        fun left => (left, left + 1) := by
  rfl

/-- For a valid selected position, the physical context row is the
full numeric serialization of the typed adjacent word. -/
theorem selectedSwapNumericPairsProgram_run_valid
    {n : ℕ} (hpositive : 0 < n)
    (markers : List Unit) (hlen : markers.length = n)
    (chosen : Fin n) :
    selectedSwapNumericPairsProgram.run
        (markers, chosen.val) =
      (selectedSwapWordPositionsPositive hpositive chosen).map
        fun pair => (pair.1.val, pair.2.val) := by
  rw [selectedSwapNumericPairsProgram_run,
    selectedSwapWordProgram_run_positive hpositive markers hlen chosen]
  rw [List.map_map]
  apply List.map_congr_left
  intro pair hpair
  have hvalid :=
    selectedSwapWordPositionsPositive_valid hpositive chosen
      pair hpair
  cases pair with
  | mk left right =>
      simp only [Function.comp_apply]
      exact congrArg (fun value : ℕ => (left.val, value)) hvalid.symm

end SymPlGH.Problem.CaiChen
