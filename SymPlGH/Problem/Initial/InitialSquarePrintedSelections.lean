module

public import SymPlGH.Problem.Initial.InitialSquareQuerySelections
public import SymPlGH.Problem.Entrance.EntranceHalfLaneSocketRows

/-!
# Compute the original square selections from both target words

Each selected original edge keeps its old owner address. Its two
directed comparisons supply the ordered marked target words and
the two source-one carry numerals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted NativeSourceOneRoster NativeRailPiece

abbrev N_initialSquarePrintedSelections := natBitEncoding
abbrev Pair_initialSquarePrintedSelections := prodBitEncoding N_initialSquarePrintedSelections N_initialSquarePrintedSelections
abbrev InitialSquarePrintedSelections.Pairs := listBitEncoding Pair_initialSquarePrintedSelections
open InitialSquarePrintedSelections
abbrev Word_initialSquarePrintedSelections := listBitEncoding templateSocketBits
abbrev Row_initialSquarePrintedSelections := entranceHalfLaneSocketPairBits
abbrev Rows_initialSquarePrintedSelections := listBitEncoding Row_initialSquarePrintedSelections
abbrev Context_initialSquarePrintedSelections := prodBitEncoding N_initialSquarePrintedSelections Rows_initialSquarePrintedSelections
abbrev Indexed_initialSquarePrintedSelections := prodBitEncoding N_initialSquarePrintedSelections Pair_initialSquarePrintedSelections
abbrev Source_initialSquarePrintedSelections := prodBitEncoding Context_initialSquarePrintedSelections Indexed_initialSquarePrintedSelections

def squareRawSelectionProgram (alphabet : ℕ) :
    Program ((ℕ × List (List TemplateSocket × List TemplateSocket)) × (ℕ × (ℕ × ℕ)))
      InitialSquareQuerySelection Source_initialSquarePrintedSelections initialSquareQuerySelectionBits := by
  let context := projectFirst Context_initialSquarePrintedSelections Indexed_initialSquarePrintedSelections
  let size := (projectFirst N_initialSquarePrintedSelections Rows_initialSquarePrintedSelections).comp context
  let all := (projectSecond N_initialSquarePrintedSelections Rows_initialSquarePrintedSelections).comp context
  let selected := projectSecond Context_initialSquarePrintedSelections Indexed_initialSquarePrintedSelections
  let rank := (projectFirst N_initialSquarePrintedSelections Pair_initialSquarePrintedSelections).comp selected
  let labels := (projectSecond N_initialSquarePrintedSelections Pair_initialSquarePrintedSelections).comp selected
  let before := (projectFirst N_initialSquarePrintedSelections N_initialSquarePrintedSelections).comp labels
  let after := (projectSecond N_initialSquarePrintedSelections N_initialSquarePrintedSelections).comp labels
  let right := subtract.comp (before.fanout (constant Source_initialSquarePrintedSelections N_initialSquarePrintedSelections alphabet))
  let even := add.comp (rank.fanout rank)
  let odd := add.comp (even.fanout (constant Source_initialSquarePrintedSelections N_initialSquarePrintedSelections 1))
  let target (i : Program _ _ Source_initialSquarePrintedSelections N_initialSquarePrintedSelections) :=
    (projectSecond Word_initialSquarePrintedSelections Word_initialSquarePrintedSelections).comp ((selectFramedListGetD Row_initialSquarePrintedSelections ([],[])).comp (i.fanout all))
  let ports := (reverseFramedList templateSocketBits).comp
    ((appendFramedList templateSocketBits).comp ((target odd).fanout (target even)))
  exact (add.comp (size.fanout rank)).fanout ((after.fanout right).fanout ports)

/-- Print an exact square selection per original signed edge. -/
def initialSquarePrintedSelectionsProgram (alphabet : ℕ) :
    Program ((ℕ × List (List TemplateSocket × List TemplateSocket)) × List (ℕ × ℕ))
      (List InitialSquareQuerySelection) (prodBitEncoding Context_initialSquarePrintedSelections Pairs)
          (listBitEncoding initialSquareQuerySelectionBits) :=
  let original := projectFirst Context_initialSquarePrintedSelections Pairs
  let labels := (enumerateFramedList Pair_initialSquarePrintedSelections).comp (projectSecond Context_initialSquarePrintedSelections Pairs)
  (retainedWordRow (squareRawSelectionProgram alphabet)).comp (original.fanout labels)

end SymPlGH.Record
