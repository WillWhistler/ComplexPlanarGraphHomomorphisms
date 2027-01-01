module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeArchive
public import SymPlGH.Problem.Folded.FoldedSubdivisionWordRows
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Extend the seed coefficient index with the measured subdivision

An added site has one coefficient handle for its signed cup recipe.
The key range starts after the full original atlas. The original
coefficient handles and original source rows remain at their old
addresses, and the added cups contribute no new occupied source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A coefficient store with its site index and the base key and
ordered words of the added cup catalogue. -/
abbrev FoldedSubdivisionCoefficientIndex :=
  (FoldedOwnerRecipeStore × List (Option ℕ)) × (ℕ × List (Option FoldedSubdivisionCupWords))

abbrev N_foldedSubdivisionCoefficients := natBitEncoding
abbrev W_foldedSubdivisionCoefficients := foldedSubdivisionCupWordsBits
abbrev FoldedSubdivisionCoefficients.Cup := optionBitEncoding W_foldedSubdivisionCoefficients
open FoldedSubdivisionCoefficients
abbrev FoldedSubdivisionCoefficients.Cups := listBitEncoding Cup
abbrev FoldedSubdivisionCoefficients.Store := foldedOwnerRecipeStoreBits
abbrev Row_foldedSubdivisionCoefficients := foldedOwnerRecipeEntryBits
abbrev FoldedSubdivisionCoefficients.Archive := foldedOwnerRecipeArchiveBits
abbrev FoldedSubdivisionCoefficients.Sources := foldedOwnerSourceArchiveBits
abbrev FoldedSubdivisionCoefficients.Index := listBitEncoding (optionBitEncoding N_foldedSubdivisionCoefficients)
abbrev Catalog := prodBitEncoding N_foldedSubdivisionCoefficients Cups
abbrev Output_foldedSubdivisionCoefficients := prodBitEncoding (prodBitEncoding Store Index) Catalog
abbrev Entry_foldedSubdivisionCoefficients := prodBitEncoding N_foldedSubdivisionCoefficients Cup
abbrev FoldedSubdivisionCoefficients.At := prodBitEncoding N_foldedSubdivisionCoefficients Entry_foldedSubdivisionCoefficients
abbrev Input_foldedSubdivisionCoefficients := prodBitEncoding Store Cups
abbrev FoldedSubdivisionCoefficients.Request := prodBitEncoding Store foldedSubdivisionWordInputBits

/-- The bit encoding of `FoldedSubdivisionCoefficientIndex`. -/
abbrev foldedSubdivisionCoefficientIndexBits : BitEncoding FoldedSubdivisionCoefficientIndex := Output_foldedSubdivisionCoefficients

/-- The polynomial-time program sending `(base,i,cup)` to `.inl (base+i)`. -/
def subdivisionLeafProgram : Program (ℕ × (ℕ × Option FoldedSubdivisionCupWords))
    (FoldedOwnerRecipeEntry) At Row_foldedSubdivisionCoefficients :=
  let i := (projectFirst N_foldedSubdivisionCoefficients Cup).comp (projectSecond N_foldedSubdivisionCoefficients Entry_foldedSubdivisionCoefficients)
  (sumInl N_foldedSubdivisionCoefficients foldedOwnerRecipeBodyEntryBits).comp
    (add.comp ((projectFirst N_foldedSubdivisionCoefficients Entry_foldedSubdivisionCoefficients).fanout i))

/-- The leaf of cup `i` is the left leaf `base + i`. -/
theorem subdivisionLeafProgram_run (base i : ℕ) (cup : Option FoldedSubdivisionCupWords) :
    subdivisionLeafProgram.run (base,i,cup) = .inl (base+i) := rfl

/-- The polynomial-time program sending `(base,i,cup)` to `cup.map (fun _ => base+i)`. -/
def subdivisionHandleProgram : Program (ℕ × (ℕ × Option FoldedSubdivisionCupWords))
    (Option ℕ) At (optionBitEncoding N_foldedSubdivisionCoefficients) :=
  let entry := projectSecond N_foldedSubdivisionCoefficients Entry_foldedSubdivisionCoefficients
  let i := (projectFirst N_foldedSubdivisionCoefficients Cup).comp entry
  let cup := (projectSecond N_foldedSubdivisionCoefficients Cup).comp entry
  let good := (optionIsSome W_foldedSubdivisionCoefficients).comp cup
  let addr := (optionSome N_foldedSubdivisionCoefficients).comp (add.comp ((projectFirst N_foldedSubdivisionCoefficients Entry_foldedSubdivisionCoefficients).fanout i))
  (selectByBool (optionBitEncoding N_foldedSubdivisionCoefficients)).comp (good.fanout (addr.fanout (constant At (optionBitEncoding N_foldedSubdivisionCoefficients) none)))

/-- The handle of cup `i` is `base + i` when the cup is present, and `none` otherwise. -/
theorem subdivisionHandleProgram_run (base i : ℕ) (cup : Option FoldedSubdivisionCupWords) :
    subdivisionHandleProgram.run (base,i,cup) = cup.map (fun _ => base+i) := by
  cases cup <;> rfl

def originalHandleProgram :
    Program (Unit × (ℕ × (FoldedOwnerRecipeEntry))) (Option ℕ)
      (prodBitEncoding unitBitEncoding (prodBitEncoding N_foldedSubdivisionCoefficients Row_foldedSubdivisionCoefficients)) (optionBitEncoding N_foldedSubdivisionCoefficients) :=
  (optionSome N_foldedSubdivisionCoefficients).comp
    ((projectFirst N_foldedSubdivisionCoefficients Row_foldedSubdivisionCoefficients).comp (projectSecond unitBitEncoding (prodBitEncoding N_foldedSubdivisionCoefficients Row_foldedSubdivisionCoefficients)))

set_option maxRecDepth 1550 in
def appendSubdivisionCoefficientIndex :
    Program (FoldedOwnerRecipeStore × List (Option FoldedSubdivisionCupWords))
      FoldedSubdivisionCoefficientIndex Input_foldedSubdivisionCoefficients Output_foldedSubdivisionCoefficients := by
  let seed := projectFirst Store Cups
  let cups := projectSecond Store Cups
  let rows := (projectFirst Archive Sources).comp seed
  let sources := (projectSecond Archive Sources).comp seed
  let base := (lengthFramedList (listBitEncoding foldedVacuumSourceBits)).comp sources
  let leaves := (indexedRetainedWordRow subdivisionLeafProgram).comp (base.fanout cups)
  let raised := (appendFramedList Row_foldedSubdivisionCoefficients).comp (rows.fanout leaves)
  let old := (indexedRetainedWordRow originalHandleProgram).comp
    ((constant Input_foldedSubdivisionCoefficients unitBitEncoding ()).fanout rows)
  let count := (lengthFramedList Row_foldedSubdivisionCoefficients).comp rows
  let new := (indexedRetainedWordRow subdivisionHandleProgram).comp (count.fanout cups)
  let sites := (appendFramedList (optionBitEncoding N_foldedSubdivisionCoefficients)).comp (old.fanout new)
  exact ((raised.fanout sources).fanout sites).fanout (base.fanout cups)

attribute [local irreducible] foldedSubdivisionWordRowsProgram appendSubdivisionCoefficientIndex

/-- Append exactly the signed cup rows printed by the measured
subdivision. A missing directory entry stays missing in the site index. -/
def foldedSubdivisionCoefficientIndexProgram :
    Program (FoldedOwnerRecipeStore × FoldedSubdivisionWordInput)
      FoldedSubdivisionCoefficientIndex Request Output_foldedSubdivisionCoefficients :=
  let input := projectSecond Store foldedSubdivisionWordInputBits
  let cups := (appendFramedList Cup).comp (foldedSubdivisionWordRowsProgram.comp input)
  appendSubdivisionCoefficientIndex.comp ((projectFirst Store foldedSubdivisionWordInputBits).fanout cups)

end SymPlGH.Record
