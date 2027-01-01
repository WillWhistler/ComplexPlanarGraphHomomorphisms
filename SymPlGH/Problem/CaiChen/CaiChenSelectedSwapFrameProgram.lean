module

public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapWordPartition
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSequenceClassBridge

/-!
# A source-paid selected-coordinate frame writer

The input carries the full marker row, original frame rows and chosen
binary position. The program prints the adjacent word from that same
marker row, then runs the capped frame fold. Every stage is a
standard-TM2 program on the complete physical source.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Markers_caiChenSelectedSwapFrameProgram := listBitEncoding unitBitEncoding
abbrev Rows_caiChenSelectedSwapFrameProgram (d : ℕ) :=
  listBitEncoding (listBitEncoding (finBitEncoding d))
abbrev CaiChenSelectedSwapFrameProgram.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenSelectedSwapFrameProgram (Rows_caiChenSelectedSwapFrameProgram d)
open CaiChenSelectedSwapFrameProgram

/-- Print the selected adjacent word and run the source-paid capped
frame fold in one costed program. -/
noncomputable def selectedSwapCappedFrameProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) × ℕ)
      (List Unit × List (List (Fin d)))
      (prodBitEncoding (Source d) natBitEncoding)
      (Source d) := by
  let Input := prodBitEncoding (Source d) natBitEncoding
  let state : Program _ _ Input (Source d) :=
    projectFirst (Source d) natBitEncoding
  let markers : Program _ _ Input Markers_caiChenSelectedSwapFrameProgram :=
    (projectFirst Markers_caiChenSelectedSwapFrameProgram (Rows_caiChenSelectedSwapFrameProgram d)).comp state
  let chosen : Program _ _ Input natBitEncoding :=
    projectSecond (Source d) natBitEncoding
  let word : Program _ _ Input
      (listBitEncoding natBitEncoding) :=
    selectedSwapWordProgram.comp (markers.fanout chosen)
  exact (adjacentCompressedCappedSequenceProgram
    d default operation).comp (state.fanout word)

/-- The selected swap frame program computes the capped frame. -/
@[simp] theorem selectedSwapCappedFrameProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d))) (chosen : ℕ) :
    (selectedSwapCappedFrameProgram d default operation).run
        ((markers, rows), chosen) =
      (adjacentCompressedCappedSequenceProgram
        d default operation).run
          ((markers, rows),
            selectedSwapWordProgram.run (markers, chosen)) := by
  rfl

end SymPlGH.Problem.CaiChen
