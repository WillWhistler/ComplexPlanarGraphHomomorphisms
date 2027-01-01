module

public import SymPlGH.Problem.Entrance.EntranceSquarePaidQuery
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Read coefficient rows from the official entrance directory

An original vertex keeps its row. A signed comparison keeps the
first row of its physical triplet after the expanded prefix. The
vacuum addresses stored inside a retained row keep their original
numbers in the paid layout.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record

variable {l r : ℕ} (P : Presentation l r)

abbrev N_emittedEntranceCoefficients := natBitEncoding
abbrev W_emittedEntranceCoefficients := unaryNatBitEncoding
abbrev Row_emittedEntranceCoefficients := foldedOwnerVacuumRowBits
abbrev Rows_emittedEntranceCoefficients := listBitEncoding Row_emittedEntranceCoefficients
abbrev EmittedEntranceCoefficients.Picks := listBitEncoding entranceComparisonSelectionBits
open EmittedEntranceCoefficients
abbrev Site_emittedEntranceCoefficients := entrancePaidOwnerRowBits P
abbrev EmittedEntranceCoefficients.Selection := entranceOriginalSquareSelectionBits P
abbrev EmittedEntranceCoefficients.Original := prodBitEncoding (listBitEncoding (Site_emittedEntranceCoefficients (P := P))) (listBitEncoding (Selection (P := P)))
abbrev EmittedEntranceCoefficients.Geometry := prodBitEncoding (prodBitEncoding W_emittedEntranceCoefficients W_emittedEntranceCoefficients) Picks
abbrev Raw_emittedEntranceCoefficients := entranceSquarePaidQueryInputBits P
abbrev EmittedEntranceCoefficients.Request := prodBitEncoding (Raw_emittedEntranceCoefficients P) Rows_emittedEntranceCoefficients
abbrev Context_emittedEntranceCoefficients := prodBitEncoding N_emittedEntranceCoefficients Rows_emittedEntranceCoefficients
abbrev Read_emittedEntranceCoefficients := prodBitEncoding Context_emittedEntranceCoefficients (prodBitEncoding N_emittedEntranceCoefficients entranceComparisonSelectionBits)

def emittedComparisonRowProgram :
    Program ((ℕ × List FoldedOwnerVacuumRow) × (ℕ × EntranceComparisonSelection)) FoldedOwnerVacuumRow Read_emittedEntranceCoefficients Row_emittedEntranceCoefficients :=
  let saved := projectFirst Context_emittedEntranceCoefficients (prodBitEncoding N_emittedEntranceCoefficients entranceComparisonSelectionBits)
  let base := (projectFirst N_emittedEntranceCoefficients Rows_emittedEntranceCoefficients).comp saved
  let all := (projectSecond N_emittedEntranceCoefficients Rows_emittedEntranceCoefficients).comp saved
  let index := (projectFirst N_emittedEntranceCoefficients entranceComparisonSelectionBits).comp
    (projectSecond Context_emittedEntranceCoefficients (prodBitEncoding N_emittedEntranceCoefficients entranceComparisonSelectionBits))
  let stride := multiplication.comp ((constant Read_emittedEntranceCoefficients N_emittedEntranceCoefficients 3).fanout index)
  (selectFramedListGetD Row_emittedEntranceCoefficients (none,none)).comp ((add.comp (base.fanout stride)).fanout all)

/-- Select the old coefficient graph from the same directory
returned by the legal query. Comparison and square counts are read
from the compiler's actual input, which bounds the scan. -/
def emittedSquareCoefficientRowsProgram :
    Program (EntranceSquarePaidQueryInput P × List FoldedOwnerVacuumRow) (List FoldedOwnerVacuumRow)
      (Request P) Rows_emittedEntranceCoefficients := by
  let raw := projectFirst (Raw_emittedEntranceCoefficients P) Rows_emittedEntranceCoefficients
  let all := projectSecond (Raw_emittedEntranceCoefficients P) Rows_emittedEntranceCoefficients
  let original := (projectFirst (Original P) Geometry).comp raw
  let oldCount := (lengthFramedList (Site_emittedEntranceCoefficients (P := P))).comp
    ((projectFirst (listBitEncoding (Site_emittedEntranceCoefficients (P := P))) (listBitEncoding (Selection (P := P)))).comp original)
  let squareCount := (lengthFramedList (Selection (P := P))).comp
    ((projectSecond (listBitEncoding (Site_emittedEntranceCoefficients (P := P))) (listBitEncoding (Selection (P := P)))).comp original)
  let base := add.comp (oldCount.fanout (add.comp (squareCount.fanout squareCount)))
  let picks := (projectSecond (prodBitEncoding W_emittedEntranceCoefficients W_emittedEntranceCoefficients) Picks).comp ((projectSecond (Original P) Geometry).comp raw)
  let comparisons := (indexedRetainedWordRow emittedComparisonRowProgram).comp ((base.fanout all).fanout picks)
  let retained := (takeFramedList Row_emittedEntranceCoefficients).comp (oldCount.fanout all)
  exact (appendFramedList Row_emittedEntranceCoefficients).comp (retained.fanout comparisons)

end SymPlGH.TwoSorted.NativeSourceOneRoster
