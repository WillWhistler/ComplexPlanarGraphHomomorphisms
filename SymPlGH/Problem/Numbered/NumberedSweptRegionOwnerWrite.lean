module

public import SymPlGH.Problem.Numbered.NumberedRegionOwnerWrite
public import SymPlGH.Problem.Swept.SweptRegionOwnerCharge

/-!
# Install the swept owner with both gathered shores
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2500

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

abbrev N_numberedSweptRegionOwnerWrite := natBitEncoding
abbrev Key_numberedSweptRegionOwnerWrite := optionBitEncoding N_numberedSweptRegionOwnerWrite
abbrev NumberedSweptRegionOwnerWrite.Labels := prodBitEncoding Key_numberedSweptRegionOwnerWrite Key_numberedSweptRegionOwnerWrite
open NumberedSweptRegionOwnerWrite
abbrev NumberedSweptRegionOwnerWrite.Prepared := foldedRegionPreparedCutBits
abbrev NumberedSweptRegionOwnerWrite.Numbered := numberedFoldedReplayOwnersBits
abbrev NumberedSweptRegionOwnerWrite.Roster := listBitEncoding foldedVacuumSourceBits
abbrev Rows_numberedSweptRegionOwnerWrite := prodBitEncoding Roster Roster
abbrev NumberedSweptRegionOwnerWrite.Names := listBitEncoding N_numberedSweptRegionOwnerWrite
abbrev NumberedSweptRegionOwnerWrite.Plan := foldedRegionOwnerPlanBits
abbrev Body_numberedSweptRegionOwnerWrite := foldedRegionRecipeBodyBits
abbrev NumberedSweptRegionOwnerWrite.Coeff := foldedSubdivisionCoefficientIndexBits

/-- The input of the swept owner write: the replay owners, the prepared cut, and the two gathered
    shores. -/
abbrev NumberedSweptRegionOwnerWriteInput :=
  NumberedFoldedReplayOwners × (FoldedRegionPreparedCut × (List FoldedVacuumSource × List FoldedVacuumSource))

/-- The bit encoding of `NumberedSweptRegionOwnerWriteInput`. -/
abbrev numberedSweptRegionOwnerWriteInputBits : BitEncoding NumberedSweptRegionOwnerWriteInput :=
  prodBitEncoding Numbered (prodBitEncoding Prepared Rows_numberedSweptRegionOwnerWrite)

abbrev Input_numberedSweptRegionOwnerWrite := numberedSweptRegionOwnerWriteInputBits

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ}
  (bank : CurrentBanks host Right Left) (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

attribute [local irreducible] CurrentBanks.gatherSlotsProgram appendSweptRegionOwnerRecipeProgram
  installPreparedRegionRecipeProgram installNumberedOwnerRecipeProgram

/-- Both slots of the written row are obtained from the same
gather of the transported source list. -/
def numberedSweptRegionOwnerWriteProgram :
    Program NumberedSweptRegionOwnerWriteInput (Option NumberedFoldedReplayOwners) Input_numberedSweptRegionOwnerWrite
        (optionBitEncoding Numbered) := by
  let payload := projectSecond Labels Input_numberedSweptRegionOwnerWrite
  let old := (projectFirst Numbered (prodBitEncoding Prepared Rows_numberedSweptRegionOwnerWrite)).comp payload
  let cut := (projectFirst Prepared Rows_numberedSweptRegionOwnerWrite).comp ((projectSecond Numbered (prodBitEncoding Prepared Rows_numberedSweptRegionOwnerWrite)).comp payload)
  let region := (projectSecond Coeff (prodBitEncoding Names (prodBitEncoding Plan Body_numberedSweptRegionOwnerWrite))).comp cut
  let body := (projectSecond Plan Body_numberedSweptRegionOwnerWrite).comp ((projectSecond Names (prodBitEncoding Plan Body_numberedSweptRegionOwnerWrite)).comp region)
  let rows := (projectSecond Prepared Rows_numberedSweptRegionOwnerWrite).comp ((projectSecond Numbered (prodBitEncoding Prepared Rows_numberedSweptRegionOwnerWrite)).comp payload)
  let recipe := body.fanout (rows.fanout (projectFirst Labels Input_numberedSweptRegionOwnerWrite))
  let write := (installPreparedRegionRecipeProgram appendSweptRegionOwnerRecipeProgram).comp
    (recipe.fanout (old.fanout cut))
  let moved := (projectSecond Roster Roster).comp
    ((projectSecond Prepared Rows_numberedSweptRegionOwnerWrite).comp (projectSecond Numbered (prodBitEncoding Prepared Rows_numberedSweptRegionOwnerWrite)))
  let slot := (projectSecond N_numberedSweptRegionOwnerWrite CurrentBanks.printedSlotBits).comp
    (projectSecond N_numberedSweptRegionOwnerWrite (prodBitEncoding N_numberedSweptRegionOwnerWrite CurrentBanks.printedSlotBits))
  let labels := (bank.gatherSlotsProgram right left).comp ((mapFramedList slot).comp moved)
  exact (bindOptionWithRetained write (none,none)).comp (labels.fanout (Program.identity Input_numberedSweptRegionOwnerWrite))

/-- The owner write program installs the swept owners of a prepared cut. -/
theorem numberedSweptRegionOwnerWriteProgram_run (old : NumberedFoldedReplayOwners)
    (cut : FoldedRegionPreparedCut) (original moved : List FoldedVacuumSource) :
    (numberedSweptRegionOwnerWriteProgram bank right left).run (old,cut,original,moved) =
      ((bank.gatherSlotsProgram right left).run (moved.map (fun row => row.2.2))).bind (fun labels =>
        let store := appendSweptRegionOwnerRecipe cut.1.1.1 (cut.2.2.2,(original,moved),labels)
        installNumberedOwnerRecipeProgram.run (old,cut.2.1,store,cut.1.2)) := by
  have slot : ((projectSecond N_numberedSweptRegionOwnerWrite CurrentBanks.printedSlotBits).comp
      (projectSecond N_numberedSweptRegionOwnerWrite (prodBitEncoding N_numberedSweptRegionOwnerWrite CurrentBanks.printedSlotBits))).run =
      (fun row : FoldedVacuumSource => row.2.2) := rfl
  simp only [numberedSweptRegionOwnerWriteProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,Program.identity_run,slot,mapFramedList_run,bindOptionWithRetained_run,
    installPreparedRegionRecipeProgram_run,appendSweptRegionOwnerRecipeProgram_run]

/-- A successful sweep uses the actual sealed coefficient address
and the correct surviving source on each occupied shore. -/
theorem numberedSweptRegionOwnerWriteProgram_atGather (old : NumberedFoldedReplayOwners)
    (cut : FoldedRegionPreparedCut) (original moved : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ)
    (gathered : (bank.gatherSlotsProgram right left).run (moved.map (fun row => row.2.2)) = some labels) :
    let sources := sweptRegionRetainedSources labels original cut.1.1.1.2
    let store := appendSweptRegionOwnerRecipe cut.1.1.1 (cut.2.2.2,(original,moved),labels)
    let index := appendLiveCoefficientHandleProgram.run (old.1.2.1,cut.2.1,cut.1.1.1.1.length)
    let sites := foldedNextOwnerNamesProgram.run (old.2,cut.2.1,old.1.1.2.length)
    (numberedSweptRegionOwnerWriteProgram bank right left).run (old,cut,original,moved) =
      some (((store,clearRetiredOwnerRowsProgram.run (cut.2.1,old.1.1.2) ++ [sources.1]),index,cut.1.2),sites) := by
  intro sources store index sites
  rw [numberedSweptRegionOwnerWriteProgram_run,gathered,Option.bind_some]
  exact installNumberedOwnerRecipeProgram_atAppended old cut.2.1 store cut.1.2 cut.1.1.1.1
    (.region (none,cut.2.2.2,sources.1,original,moved)) sources.1 rfl rfl

end SymPlGH.Record
