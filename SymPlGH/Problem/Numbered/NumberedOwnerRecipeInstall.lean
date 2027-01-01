module

public import SymPlGH.Problem.Folded.FoldedLiveWindowPrepare
public import SymPlGH.Problem.Live.LiveFoldedCoefficientAppend

/-!
# Install a written coefficient at its new stable owner site

The live row and handle come from the last immutable coefficient.
Retired sites are cleared in place, and surviving sites keep their order.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2350

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_numberedOwnerRecipeInstall := natBitEncoding
abbrev Row_numberedOwnerRecipeInstall := foldedOwnerVacuumRowBits
abbrev NumberedOwnerRecipeInstall.Directory := listBitEncoding Row_numberedOwnerRecipeInstall
open NumberedOwnerRecipeInstall
abbrev NumberedOwnerRecipeInstall.Index := listBitEncoding (optionBitEncoding N_numberedOwnerRecipeInstall)
abbrev NumberedOwnerRecipeInstall.Owners := liveFoldedOwnersBits
abbrev NumberedOwnerRecipeInstall.Store := foldedOwnerRecipeStoreBits
abbrev NumberedOwnerRecipeInstall.Archive := foldedOwnerRecipeArchiveBits
abbrev NumberedOwnerRecipeInstall.Sources := foldedOwnerSourceArchiveBits
abbrev Sites_numberedOwnerRecipeInstall := listBitEncoding N_numberedOwnerRecipeInstall
abbrev NumberedOwnerRecipeInstall.Live := liveFoldedReplayOwnersBits
abbrev NumberedOwnerRecipeInstall.Numbered := numberedFoldedReplayOwnersBits
abbrev NumberedOwnerRecipeInstall.Cups := prodBitEncoding N_numberedOwnerRecipeInstall (listBitEncoding (optionBitEncoding foldedSubdivisionCupWordsBits))
abbrev NumberedOwnerRecipeInstall.Extra := prodBitEncoding Index Cups
abbrev NumberedOwnerRecipeInstall.Update := prodBitEncoding Sites_numberedOwnerRecipeInstall (prodBitEncoding Store Cups)
abbrev Input_numberedOwnerRecipeInstall := prodBitEncoding Numbered Update

/-- The input of the owner recipe install: the current replay owners, the live row, and the written
    owner recipe. -/
abbrev NumberedOwnerRecipeInstallInput := NumberedFoldedReplayOwners ×
  (List ℕ × (FoldedOwnerRecipeStore × (ℕ × List (Option FoldedSubdivisionCupWords))))

attribute [local irreducible] installLiveFoldedOwnerProgram appendLiveCoefficientHandleProgram
    foldedNextOwnerNamesProgram

/-- The program that installs a written coefficient recipe at its new stable owner site, or reports
    failure. -/
def installNumberedOwnerRecipeProgram : Program NumberedOwnerRecipeInstallInput
    (Option NumberedFoldedReplayOwners) Input_numberedOwnerRecipeInstall (optionBitEncoding Numbered) := by
  let previous := projectFirst Numbered Update
  let live := (projectFirst Live Sites_numberedOwnerRecipeInstall).comp previous
  let roster := (projectSecond Live Sites_numberedOwnerRecipeInstall).comp previous
  let data := projectSecond Numbered Update
  let retired := (projectFirst Sites_numberedOwnerRecipeInstall (prodBitEncoding Store Cups)).comp data
  let append := (projectSecond Sites_numberedOwnerRecipeInstall (prodBitEncoding Store Cups)).comp data
  let store := (projectFirst Store Cups).comp append
  let cups := (projectSecond Store Cups).comp append
  let directory := (projectSecond Store Directory).comp ((projectFirst Owners Extra).comp live)
  let index := (projectFirst Index Cups).comp ((projectSecond Owners Extra).comp live)
  let archive := (projectFirst Archive Sources).comp store
  let handle := subtract.comp (((lengthFramedList foldedOwnerRecipeEntryBits).comp archive).fanout
    (constant Input_numberedOwnerRecipeInstall N_numberedOwnerRecipeInstall 1))
  let fresh := (lengthFramedList Row_numberedOwnerRecipeInstall).comp directory
  let row := installLiveFoldedOwnerProgram.comp (store.fanout (retired.fanout directory))
  let handles := appendLiveCoefficientHandleProgram.comp (index.fanout (retired.fanout handle))
  let names := foldedNextOwnerNamesProgram.comp (roster.fanout (retired.fanout fresh))
  let data := (handles.fanout cups).fanout names
  let assemble := associateLeftProduct Owners Extra Sites_numberedOwnerRecipeInstall
  let withIndex := mapOptionWithRetained assemble (([],[]),[])
  exact (mapOptionProgram (projectSecond Owners Numbered) ((([],[]),[]),(((([],[]),[]),[],0,[]),[]))).comp
    (withIndex.comp (row.fanout data) :
      Program NumberedOwnerRecipeInstallInput (Option (LiveFoldedOwners × NumberedFoldedReplayOwners)) Input_numberedOwnerRecipeInstall
        (optionBitEncoding (prodBitEncoding Owners Numbered)))

/-- The install program installs a written owner recipe. -/
theorem installNumberedOwnerRecipeProgram_run (old : NumberedFoldedReplayOwners) (retired : List ℕ)
    (store : FoldedOwnerRecipeStore) (cups : ℕ × List (Option FoldedSubdivisionCupWords)) :
    let handle := store.1.length-1
    let fresh := old.1.1.2.length
    let index := appendLiveCoefficientHandleProgram.run (old.1.2.1,retired,handle)
    let names := foldedNextOwnerNamesProgram.run (old.2,retired,fresh)
    installNumberedOwnerRecipeProgram.run (old,retired,store,cups) =
      (installLiveFoldedOwnerProgram.run (store,retired,old.1.1.2)).map
        (fun next => ((next,index,cups),names)) := by
  simp only [installNumberedOwnerRecipeProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,lengthFramedList_run,subtract_run,constant_run,mapOptionWithRetained_run,
    mapOptionProgram_run,Option.map_map,associateLeftProduct_run,Function.comp_def]

/-- The same appended row gives both the stable coefficient handle and
the retained bank/source pair. -/
theorem installNumberedOwnerRecipeProgram_atAppended (old : NumberedFoldedReplayOwners) (retired : List ℕ)
    (store : FoldedOwnerRecipeStore) (cups : ℕ × List (Option FoldedSubdivisionCupWords))
    (prior : List FoldedOwnerRecipeEntry) (entry : FoldedOwnerRecipeEntry) (slot : FoldedOwnerVacuumRow)
    (appended : store.1 = prior ++ [entry]) (occupied : entry.vacuum = some slot) :
    let index := appendLiveCoefficientHandleProgram.run (old.1.2.1,retired,prior.length)
    let roster := foldedNextOwnerNamesProgram.run (old.2,retired,old.1.1.2.length)
    installNumberedOwnerRecipeProgram.run (old,retired,store,cups) =
      some (((store,clearRetiredOwnerRowsProgram.run (retired,old.1.1.2) ++ [slot]),index,cups),roster) := by
  rw [installNumberedOwnerRecipeProgram_run,installLiveFoldedOwnerProgram_run,appended]
  simp [occupied]

end SymPlGH.Record
