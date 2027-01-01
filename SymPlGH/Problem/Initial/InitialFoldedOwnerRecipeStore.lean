module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeArchive
public import SymPlGH.Problem.EmittedEntranceCoefficients

/-!
# Seed the owner recipe from the emitted entrance coefficients

Coefficient archive positions use the original vertices and
comparisons in their compact order. Each leaf keeps its physical
atlas address as printed by the legal entrance writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Record SymPlGH.Complexity.Structured

abbrev N_initialFoldedOwnerRecipeStore := natBitEncoding
abbrev Row_initialFoldedOwnerRecipeStore := foldedOwnerVacuumRowBits
abbrev Rows_initialFoldedOwnerRecipeStore := listBitEncoding Row_initialFoldedOwnerRecipeStore
abbrev Pair_initialFoldedOwnerRecipeStore := prodBitEncoding N_initialFoldedOwnerRecipeStore N_initialFoldedOwnerRecipeStore
abbrev At_initialFoldedOwnerRecipeStore := prodBitEncoding Pair_initialFoldedOwnerRecipeStore (prodBitEncoding N_initialFoldedOwnerRecipeStore Row_initialFoldedOwnerRecipeStore)
abbrev Source_initialFoldedOwnerRecipeStore := listBitEncoding foldedVacuumSourceBits
abbrev Recipe_initialFoldedOwnerRecipeStore := foldedOwnerRecipeEntryBits

def initialCoefficientLeaf :
    Program ((ℕ × ℕ) × (ℕ × FoldedOwnerVacuumRow)) (FoldedOwnerRecipeEntry) At_initialFoldedOwnerRecipeStore Recipe_initialFoldedOwnerRecipeStore := by
  let data := projectFirst Pair_initialFoldedOwnerRecipeStore (prodBitEncoding N_initialFoldedOwnerRecipeStore Row_initialFoldedOwnerRecipeStore)
  let count := (projectFirst N_initialFoldedOwnerRecipeStore N_initialFoldedOwnerRecipeStore).comp data
  let base := (projectSecond N_initialFoldedOwnerRecipeStore N_initialFoldedOwnerRecipeStore).comp data
  let index := (projectFirst N_initialFoldedOwnerRecipeStore Row_initialFoldedOwnerRecipeStore).comp (projectSecond Pair_initialFoldedOwnerRecipeStore (prodBitEncoding N_initialFoldedOwnerRecipeStore Row_initialFoldedOwnerRecipeStore))
  let original := lessThan.comp (index.fanout count)
  let comparison := subtract.comp (index.fanout count)
  let offset := multiplication.comp ((constant At_initialFoldedOwnerRecipeStore N_initialFoldedOwnerRecipeStore 3).fanout comparison)
  let physical := add.comp (base.fanout offset)
  let selected := (selectByBool N_initialFoldedOwnerRecipeStore).comp (original.fanout (index.fanout physical))
  exact (sumInl N_initialFoldedOwnerRecipeStore foldedOwnerRecipeBodyEntryBits).comp selected

variable {l r : ℕ} (P : Presentation l r)

abbrev Raw_initialFoldedOwnerRecipeStore := entranceSquarePaidQueryInputBits P
abbrev Query_initialFoldedOwnerRecipeStore := prodBitEncoding (Raw_initialFoldedOwnerRecipeStore P) Rows_initialFoldedOwnerRecipeStore
abbrev Old_initialFoldedOwnerRecipeStore := listBitEncoding (entrancePaidOwnerRowBits P)
abbrev InitialFoldedOwnerRecipeStore.Square := listBitEncoding (entranceOriginalSquareSelectionBits P)
open InitialFoldedOwnerRecipeStore
abbrev InitialFoldedOwnerRecipeStore.Geometry := prodBitEncoding (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
  (listBitEncoding entranceComparisonSelectionBits)

attribute [local irreducible] emittedSquareCoefficientRowsProgram

set_option maxRecDepth 1700 in
/-- Read the actual compact coefficient directory and keep the
physical atlas numerals, including the square-bank offsets. -/
def initialFoldedOwnerRecipeStoreProgram :
    Program (EntranceSquarePaidQueryInput P × List FoldedOwnerVacuumRow) FoldedOwnerRecipeStore
      (Query_initialFoldedOwnerRecipeStore P) foldedOwnerRecipeStoreBits := by
  let entry := projectFirst (Raw_initialFoldedOwnerRecipeStore P) Rows_initialFoldedOwnerRecipeStore
  let full := projectSecond (Raw_initialFoldedOwnerRecipeStore P) Rows_initialFoldedOwnerRecipeStore
  let physical := (projectFirst (prodBitEncoding (Old_initialFoldedOwnerRecipeStore P) (Square P)) Geometry).comp entry
  let vertices := (lengthFramedList (entrancePaidOwnerRowBits P)).comp
    ((projectFirst (Old_initialFoldedOwnerRecipeStore P) (Square P)).comp physical)
  let squares := (lengthFramedList (entranceOriginalSquareSelectionBits P)).comp
    ((projectSecond (Old_initialFoldedOwnerRecipeStore P) (Square P)).comp physical)
  let bankSites := add.comp (squares.fanout squares)
  let base := add.comp (vertices.fanout bankSites)
  let old := (indexedRetainedWordRow initialCoefficientLeaf).comp
    ((vertices.fanout base).fanout (emittedSquareCoefficientRowsProgram P))
  let source := (mapFramedList (constant Row_initialFoldedOwnerRecipeStore Source_initialFoldedOwnerRecipeStore [])).comp full
  exact old.fanout source

end SymPlGH.TwoSorted.NativeSourceOneRoster
