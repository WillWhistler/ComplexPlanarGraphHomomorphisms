module

public import SymPlGH.Problem.Numbered.NumberedSweptRegionStepCharge
public import SymPlGH.Problem.Live.LiveFoldedCoefficientAppend
/-!
# Read every installed region at its actual new site
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory

abbrev N_numberedSweptRegionStepRead := natBitEncoding
abbrev Body_numberedSweptRegionStepRead := foldedRegionRecipeBodyBits

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ}
  (bank : CurrentBanks host Right Left) (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

attribute [local irreducible] numberedSweptRegionOwnerWriteProgram

/-- The measured command is sealed on this entering state. Its
transported and original sources refer to the same physical region,
with an original source for every occupied gathered shore. -/
structure NumberedSweptRegionStepRead (old : NumberedFoldedReplayOwners)
    (command : NumberedSweptRegionCommand) (budget : ℕ) where
  cut : FoldedRegionPreparedCut
  sealed : foldedRegionPrepareCutProgram.run (old,command.1) = some cut
  labels : Option ℕ × Option ℕ
  gathered : (bank.gatherSlotsProgram right left).run (command.2.2.map (fun row => row.2.2)) = some labels
  RightLive : labels.1.isSome ↔ ∃ row ∈ command.2.1, row.2.2.1 = true
  LeftLive : labels.2.isSome ↔ ∃ row ∈ command.2.1, row.2.2.1 = false
  width : ℕ
  rosterCount : ℕ
  rosters : FoldedRegionRostersFit width rosterCount old.1.1.1.2 command.2.1 command.2.2 labels
  entry : sweptRegionOwnerEntryBitBound (Body_numberedSweptRegionStepRead.size cut.2.2.2) width rosterCount ≤ budget
  visits : (foldedOwnerWindowCupRows command.1.2.2).length ≤ budget
  wordWidths :
    ∀ pair, some pair ∈ foldedOwnerWindowCupRows command.1.2.2 → N_numberedSweptRegionStepRead.size pair.1 ≤ budget ∧ N_numberedSweptRegionStepRead.size pair.2 ≤ budget
  keyWidth : N_numberedSweptRegionStepRead.size (old.1.2.2.1+old.1.2.2.2.length+(foldedOwnerWindowCupRows command.1.2.2).length) ≤ budget
  earlier : ∀ row ∈ cut.2.2.2.2.1 ++ cut.2.2.2.2.2.1, ∀ j ∈ row.2.2, j < cut.1.1.1.1.length

namespace NumberedSweptRegionStepRead

variable {bank right left}
  {old : NumberedFoldedReplayOwners} {command : NumberedSweptRegionCommand} {budget : ℕ}
  (read : NumberedSweptRegionStepRead bank right left old command budget)

/-- The vacuum row and source archive retained by the read region. -/
abbrev retained : FoldedOwnerVacuumRow × FoldedOwnerSourceArchive :=
  sweptRegionRetainedSources read.labels command.2.1 read.cut.1.1.1.2

/-- The recipe store after appending the swept region owner recipe of the read. -/
abbrev savedStore : FoldedOwnerRecipeStore :=
  appendSweptRegionOwnerRecipe read.cut.1.1.1 (read.cut.2.2.2,command.2,read.labels)

/-- The handle of the new region: the length of the current owner row. -/
abbrev handle : ℕ := read.cut.1.1.1.1.length

/-- The archive seals before the live handles change. The new stable
site is the first unused vacuum row, regardless of the older cup keys. -/
def after : NumberedFoldedReplayOwners :=
  (((read.savedStore,clearRetiredOwnerRowsProgram.run (read.cut.2.1,old.1.1.2) ++ [read.retained.1]),
    appendLiveCoefficientHandleProgram.run (old.1.2.1,read.cut.2.1,read.handle),read.cut.1.2),
    foldedNextOwnerNamesProgram.run (old.2,read.cut.2.1,old.1.1.2.length))

attribute [local irreducible] foldedRegionPrepareCutProgram

/-- The owner step program on the old state and the command returns the state after the swept step. -/
theorem step : (numberedSweptRegionOwnerStepProgram bank right left).run (old,command) = some read.after := by
  rw [numberedSweptRegionOwnerStepProgram_run,read.sealed,Option.bind_some]
  exact numberedSweptRegionOwnerWriteProgram_atGather bank right left old read.cut command.2.1 command.2.2
    read.labels read.gathered

/-- One swept step grows the archives by one region, by as many cups as the window cup rows of the
    command, and by the persistent bit charge of the budget. -/
theorem growth : FoldedOwnerSweepGrowth old.1.archives read.after.1.archives
    1 (foldedOwnerWindowCupRows command.1.2.2).length (foldedOwnerPersistentBitCharge budget) :=
  numberedSweptRegionOwnerStepProgram_counted bank right left old read.after command read.cut read.labels
    read.sealed read.gathered read.width read.rosterCount budget read.rosters read.entry read.visits
    read.wordWidths read.keyWidth read.earlier read.step

/-- One swept step allocates exactly one new owner row. -/
theorem allocated :
    read.after.1.1.2.length = old.1.1.2.length+1 ∧
      read.after.1.1.2[old.1.1.2.length]? = some read.retained.1 ∧
      read.after.1.2.1[old.1.2.1.length]? = some (some read.handle) ∧
      read.after.1.archives.1.1[read.handle]? =
        some (.region (none,read.cut.2.2.2,read.retained.1,command.2)) := by
  have vacancy : (clearRetiredOwnerRowsProgram.run (read.cut.2.1,old.1.1.2)).length = old.1.1.2.length := by
    rw [clearRetiredOwnerRowsProgram_run,List.length_mapIdx]
  refine ⟨?_,?_,(appendLiveCoefficientHandleProgram_atNew old.1.2.1 read.cut.2.1 read.handle).2,?_⟩
  · change (clearRetiredOwnerRowsProgram.run (read.cut.2.1,old.1.1.2) ++ [read.retained.1]).length = _
    rw [List.length_append,List.length_singleton,vacancy]
  · change (clearRetiredOwnerRowsProgram.run (read.cut.2.1,old.1.1.2) ++ [read.retained.1])[old.1.1.2.length]? = _
    rw [← vacancy,List.getElem?_concat_length]
  · exact (appendSweptRegionOwnerRecipe_atIndex read.cut.1.1.1 (read.cut.2.2.2,command.2,read.labels)).2.2

/-- After a swept step, all live names lie below the owner count. -/
theorem namesBelow (before : ∀ name ∈ old.2, name < old.1.1.2.length) :
    ∀ name ∈ read.after.2, name < read.after.1.1.2.length := by
  intro name present
  rw [read.allocated.1]
  have alternatives := (foldedNextOwnerNamesProgram_mem old.2 read.cut.2.1 old.1.1.2.length name).mp present
  rcases alternatives with (⟨seen,_⟩ | rfl)
  · exact (before name seen).trans (Nat.lt_succ_self _)
  · exact Nat.lt_succ_self _

end NumberedSweptRegionStepRead

end SymPlGH.Record
