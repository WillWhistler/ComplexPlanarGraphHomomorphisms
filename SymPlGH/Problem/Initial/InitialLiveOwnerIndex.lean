module

public import SymPlGH.Problem.Initial.InitialFoldedSubdivisionCoefficients
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Index the original coefficient handles by physical owner site
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeSourceOneRoster

abbrev N_initialLiveOwnerIndex := natBitEncoding
abbrev Key_initialLiveOwnerIndex := optionBitEncoding N_initialLiveOwnerIndex
abbrev Index_initialLiveOwnerIndex := listBitEncoding Key_initialLiveOwnerIndex

variable {l r : ℕ} (P : Presentation l r)

abbrev Raw_initialLiveOwnerIndex := entranceSquarePaidQueryInputBits P
abbrev Original_initialLiveOwnerIndex := listBitEncoding (entrancePaidOwnerRowBits P)
abbrev Squares_initialLiveOwnerIndex := listBitEncoding (entranceOriginalSquareSelectionBits P)
abbrev Comparisons := listBitEncoding entranceComparisonSelectionBits
abbrev Counts_initialLiveOwnerIndex := prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding
abbrev InitialLiveOwnerIndex.Parts := prodBitEncoding (Original_initialLiveOwnerIndex P) (Squares_initialLiveOwnerIndex P)
open InitialLiveOwnerIndex
abbrev InitialLiveOwnerIndex.Shape := prodBitEncoding Counts_initialLiveOwnerIndex Comparisons

def originalKeyProgram : Program (Unit × (ℕ × EntrancePaidOwnerRow P)) (Option ℕ)
    (prodBitEncoding unitBitEncoding (prodBitEncoding N_initialLiveOwnerIndex (entrancePaidOwnerRowBits P))) Key_initialLiveOwnerIndex :=
  (optionSome N_initialLiveOwnerIndex).comp ((projectFirst N_initialLiveOwnerIndex (entrancePaidOwnerRowBits P)).comp
    (projectSecond unitBitEncoding (prodBitEncoding N_initialLiveOwnerIndex (entrancePaidOwnerRowBits P))))

def comparisonKeysProgram : Program (ℕ × (ℕ × EntranceComparisonSelection)) (List (Option ℕ))
    (prodBitEncoding N_initialLiveOwnerIndex (prodBitEncoding N_initialLiveOwnerIndex entranceComparisonSelectionBits)) Index_initialLiveOwnerIndex := by
  let bits := prodBitEncoding N_initialLiveOwnerIndex (prodBitEncoding N_initialLiveOwnerIndex entranceComparisonSelectionBits)
  let index := (projectFirst N_initialLiveOwnerIndex entranceComparisonSelectionBits).comp (projectSecond N_initialLiveOwnerIndex
      (prodBitEncoding N_initialLiveOwnerIndex entranceComparisonSelectionBits))
  let number := add.comp ((projectFirst N_initialLiveOwnerIndex (prodBitEncoding N_initialLiveOwnerIndex entranceComparisonSelectionBits)).fanout index)
  let born := (optionSome N_initialLiveOwnerIndex).comp number
  exact (consFramedList Key_initialLiveOwnerIndex).comp (born.fanout (constant bits Index_initialLiveOwnerIndex [none,none]))

set_option maxRecDepth 2100 in
/-- The exact paid writer's numbered original and comparison rows
receive coefficient handles. The bank-source sites have no handle. -/
def initialLiveOwnerIndexProgram :
    Program (EntranceSquarePaidQueryInput P) (List (Option ℕ)) (Raw_initialLiveOwnerIndex P) Index_initialLiveOwnerIndex := by
  let parts := projectFirst (Parts P) Shape
  let original := (projectFirst (Original_initialLiveOwnerIndex P) (Squares_initialLiveOwnerIndex P)).comp parts
  let squares := (projectSecond (Original_initialLiveOwnerIndex P) (Squares_initialLiveOwnerIndex P)).comp parts
  let comparisons := (projectSecond Counts_initialLiveOwnerIndex Comparisons).comp (projectSecond (Parts P) Shape)
  let indexed := (indexedRetainedWordRow (originalKeyProgram P)).comp ((constant (Raw_initialLiveOwnerIndex P) unitBitEncoding ()).fanout
      original)
  let absent := (flattenFramedList Key_initialLiveOwnerIndex).comp ((mapFramedList (constant (entranceOriginalSquareSelectionBits P)
    Index_initialLiveOwnerIndex [none,none])).comp squares)
  let count := (lengthFramedList (entrancePaidOwnerRowBits P)).comp original
  let appended := (flattenFramedList Key_initialLiveOwnerIndex).comp ((indexedRetainedWordRow comparisonKeysProgram).comp
    (count.fanout comparisons))
  exact (appendFramedList Key_initialLiveOwnerIndex).comp (indexed.fanout ((appendFramedList Key_initialLiveOwnerIndex).comp (absent.fanout appended)))

end SymPlGH.Record
