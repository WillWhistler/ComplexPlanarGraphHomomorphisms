module

public import SymPlGH.Problem.Folded.FoldedSubdivisionLeafRead

/-!
# Append measured cups to the persistent coefficient directory

A live site's name indexes the current site directory. That directory
stores its address in the immutable coefficient archive. An auxiliary
leaf key follows the original atlas and every earlier cup row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_persistentFoldedSubdivisionCoefficients := natBitEncoding
abbrev PersistentFoldedSubdivisionCoefficients.Cup := optionBitEncoding foldedSubdivisionCupWordsBits
open PersistentFoldedSubdivisionCoefficients
abbrev PersistentFoldedSubdivisionCoefficients.Cups := listBitEncoding Cup
abbrev PersistentFoldedSubdivisionCoefficients.Catalogue := prodBitEncoding N_persistentFoldedSubdivisionCoefficients Cups
abbrev PersistentFoldedSubdivisionCoefficients.Store := foldedOwnerRecipeStoreBits
abbrev Row_persistentFoldedSubdivisionCoefficients := foldedOwnerRecipeEntryBits
abbrev PersistentFoldedSubdivisionCoefficients.Archive := foldedOwnerRecipeArchiveBits
abbrev PersistentFoldedSubdivisionCoefficients.Sources := foldedOwnerSourceArchiveBits
abbrev PersistentFoldedSubdivisionCoefficients.Index := listBitEncoding (optionBitEncoding N_persistentFoldedSubdivisionCoefficients)
abbrev PersistentFoldedSubdivisionCoefficients.Ready := prodBitEncoding Store Index
abbrev PersistentFoldedSubdivisionCoefficients.Result := foldedSubdivisionCoefficientIndexBits
abbrev PersistentFoldedSubdivisionCoefficients.Window := foldedSubdivisionWordInputBits

set_option maxRecDepth 1800 in
def appendPersistentCupRows :
    Program (FoldedSubdivisionCoefficientIndex × List (Option FoldedSubdivisionCupWords))
      FoldedSubdivisionCoefficientIndex (prodBitEncoding Result Cups) Result := by
  let prior := projectFirst Result Cups
  let cups := projectSecond Result Cups
  let ready := (projectFirst Ready Catalogue).comp prior
  let catalogue := (projectSecond Ready Catalogue).comp prior
  let store := (projectFirst Store Index).comp ready
  let sites := (projectSecond Store Index).comp ready
  let coefficients := (projectFirst Archive Sources).comp store
  let provenance := (projectSecond Archive Sources).comp store
  let atlas := (projectFirst N_persistentFoldedSubdivisionCoefficients Cups).comp catalogue
  let earlier := (projectSecond N_persistentFoldedSubdivisionCoefficients Cups).comp catalogue
  let fresh := add.comp (atlas.fanout ((lengthFramedList Cup).comp earlier))
  let leaves := (indexedRetainedWordRow subdivisionLeafProgram).comp (fresh.fanout cups)
  let nextStore := (appendFramedList Row_persistentFoldedSubdivisionCoefficients).comp (coefficients.fanout leaves)
  let count := (lengthFramedList Row_persistentFoldedSubdivisionCoefficients).comp coefficients
  let handles := (indexedRetainedWordRow subdivisionHandleProgram).comp (count.fanout cups)
  let nextSites := (appendFramedList (optionBitEncoding N_persistentFoldedSubdivisionCoefficients)).comp (sites.fanout handles)
  let nextCupRows := (appendFramedList Cup).comp (earlier.fanout cups)
  exact ((nextStore.fanout provenance).fanout nextSites).fanout (atlas.fanout nextCupRows)

set_option maxRecDepth 1850 in
private theorem appendPersistentCupRows_run (prior : FoldedSubdivisionCoefficientIndex)
    (cups : List (Option FoldedSubdivisionCupWords)) :
    let store := prior.1.1
    let fresh := prior.2.1 + prior.2.2.length
    appendPersistentCupRows.run (prior,cups) =
      (((store.1 ++ cups.mapIdx (fun i _ => .inl (fresh+i)),store.2),
        prior.1.2 ++ cups.mapIdx (fun i cup => cup.map (fun _ => store.1.length+i))),
        (prior.2.1,prior.2.2 ++ cups)) := by
  intro store fresh
  simp only [appendPersistentCupRows,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    add_run,lengthFramedList_run,indexedRetainedWordRow_run,subdivisionLeafProgram_run,
    subdivisionHandleProgram_run,appendFramedList_run,store,fresh]

attribute [local irreducible] foldedSubdivisionWordRowsProgram appendPersistentCupRows

/-- Install the actual new cut and midpoint cups with fresh keys. -/
def persistentFoldedSubdivisionCoefficientIndexProgram :
    Program (FoldedSubdivisionCoefficientIndex × FoldedSubdivisionWordInput)
      FoldedSubdivisionCoefficientIndex (prodBitEncoding Result Window) Result :=
  let rows := foldedSubdivisionWordRowsProgram.comp (projectSecond Result Window)
  let cups := (appendFramedList Cup).comp rows
  appendPersistentCupRows.comp ((projectFirst Result Window).fanout cups)

/-- The index program updates the persistent subdivision coefficient index. -/
theorem persistentFoldedSubdivisionCoefficientIndexProgram_run (prior : FoldedSubdivisionCoefficientIndex)
    (input : FoldedSubdivisionWordInput) :
    let store := prior.1.1
    let fresh := prior.2.1 + prior.2.2.length
    let rows := foldedSubdivisionWordRowsProgram.run input
    let cups := rows.1 ++ rows.2
    persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,input) =
      (((store.1 ++ cups.mapIdx (fun i _ => .inl (fresh+i)),store.2),
        prior.1.2 ++ cups.mapIdx (fun i cup => cup.map (fun _ => store.1.length+i))),
        (prior.2.1,prior.2.2 ++ cups)) := by
  intro store fresh rows cups
  have appended : (appendFramedList Cup).run (foldedSubdivisionWordRowsProgram.run input) = cups :=
    appendFramedList_run Cup rows.1 rows.2
  simp only [persistentFoldedSubdivisionCoefficientIndexProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,appendPersistentCupRows_run,appended,store,fresh]

attribute [local irreducible] persistentFoldedSubdivisionCoefficientIndexProgram

/-- Preserve the old coefficient, live index and cup catalogue
prefixes, together with the original source provenance. -/
theorem persistentFoldedSubdivisionCoefficientIndexProgram_prefixes (prior : FoldedSubdivisionCoefficientIndex)
    (input : FoldedSubdivisionWordInput) :
    let out := persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,input)
    prior.1.1.1 <+: out.1.1.1 ∧ out.1.1.2 = prior.1.1.2 ∧ prior.1.2 <+: out.1.2 ∧
      out.2.1 = prior.2.1 ∧ prior.2.2 <+: out.2.2 := by
  rw [persistentFoldedSubdivisionCoefficientIndexProgram_run]
  exact ⟨List.prefix_append _ _,rfl,List.prefix_append _ _,rfl,List.prefix_append _ _⟩

end SymPlGH.Record
