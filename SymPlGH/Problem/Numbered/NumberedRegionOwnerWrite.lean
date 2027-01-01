module

public import SymPlGH.Problem.Folded.FoldedRegionCutPrepare
public import SymPlGH.Problem.Numbered.NumberedOwnerRecipeInstall
public import SymPlGH.Problem.RegionOwnerBankReceipt
public import SymPlGH.Complexity.Structured.OptionBindWithRetained
public import SymPlGH.Problem.RegionOwnerPreparedCharge
public import SymPlGH.Problem.Live.LiveFoldedReplayLoad

/-!
# Commit the sealed region from the selected paid cut

The prepared cut supplies the signed cup keys and complete retirement
list. The same paid bank receipt determines the attached source.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2450

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

abbrev N_numberedRegionOwnerWrite := natBitEncoding
abbrev Sites_numberedRegionOwnerWrite := listBitEncoding N_numberedRegionOwnerWrite
abbrev Ref_numberedRegionOwnerWrite := listBitEncoding (optionBitEncoding N_numberedRegionOwnerWrite)
abbrev NumberedRegionOwnerWrite.Store := foldedOwnerRecipeStoreBits
open NumberedRegionOwnerWrite
abbrev NumberedRegionOwnerWrite.Cups := prodBitEncoding N_numberedRegionOwnerWrite (listBitEncoding (optionBitEncoding foldedSubdivisionCupWordsBits))
abbrev Body_numberedRegionOwnerWrite := foldedRegionRecipeBodyBits
abbrev Forms := foldedRegionOwnerPlanBits
abbrev NumberedRegionOwnerWrite.Coeff := foldedSubdivisionCoefficientIndexBits
abbrev NumberedRegionOwnerWrite.Prepared := foldedRegionPreparedCutBits
abbrev NumberedRegionOwnerWrite.Receipt := checkerboardReplayOpenFoldReceiptBits
abbrev NumberedRegionOwnerWrite.Roster := listBitEncoding foldedVacuumSourceBits
abbrev Rows_numberedRegionOwnerWrite := prodBitEncoding Roster Roster
private abbrev Request := regionOwnerRecipeInputBits
abbrev NumberedRegionOwnerWrite.Numbered := numberedFoldedReplayOwnersBits
abbrev NumberedRegionOwnerWrite.Reply := optionBitEncoding Numbered
abbrev Data_numberedRegionOwnerWrite := prodBitEncoding Numbered Prepared

/-- The input of the region owner write: the replay owners, the prepared cut, and the sealed region
    data. -/
abbrev NumberedRegionOwnerWriteInput := NumberedFoldedReplayOwners ×
  (FoldedRegionPreparedCut × (CheckerboardReplayOpenFoldReceipt × (List FoldedVacuumSource × List FoldedVacuumSource)))

/-- The bit encoding of `NumberedRegionOwnerWriteInput`. -/
abbrev numberedRegionOwnerWriteInputBits : BitEncoding NumberedRegionOwnerWriteInput :=
  prodBitEncoding Numbered (prodBitEncoding Prepared (prodBitEncoding Receipt Rows_numberedRegionOwnerWrite))

attribute [local irreducible] appendRegionOwnerRecipeProgram installNumberedOwnerRecipeProgram
    regionOwnerBankInputProgram

/-- The polynomial-time program sending `(input,old,cut)` to `installNumberedOwnerRecipeProgram.run
    (old,cut.2.1,append.run (cut.1.1.1,input),cut.1.2)`. -/
def installPreparedRegionRecipeProgram {Input : Type} {bits : BitEncoding Input}
    (append : Program (FoldedOwnerRecipeStore × Input) FoldedOwnerRecipeStore (prodBitEncoding Store bits) Store) :
    Program (Input × (NumberedFoldedReplayOwners × FoldedRegionPreparedCut))
      (Option NumberedFoldedReplayOwners) (prodBitEncoding bits Data_numberedRegionOwnerWrite) Reply := by
  let input := projectFirst bits Data_numberedRegionOwnerWrite
  let data := projectSecond bits Data_numberedRegionOwnerWrite
  let cut := (projectSecond Numbered Prepared).comp data
  let coefficients := (projectFirst Coeff (prodBitEncoding Sites_numberedRegionOwnerWrite (prodBitEncoding Forms Body_numberedRegionOwnerWrite))).comp cut
  let retired := (projectFirst Sites_numberedRegionOwnerWrite (prodBitEncoding Forms Body_numberedRegionOwnerWrite)).comp
    ((projectSecond Coeff (prodBitEncoding Sites_numberedRegionOwnerWrite (prodBitEncoding Forms Body_numberedRegionOwnerWrite))).comp cut)
  let store := (projectFirst Store Ref_numberedRegionOwnerWrite).comp ((projectFirst (prodBitEncoding Store Ref_numberedRegionOwnerWrite) Cups).comp coefficients)
  let cups := (projectSecond (prodBitEncoding Store Ref_numberedRegionOwnerWrite) Cups).comp coefficients
  let archive := append.comp (store.fanout input)
  let old := (projectFirst Numbered Prepared).comp data
  exact installNumberedOwnerRecipeProgram.comp (old.fanout (retired.fanout (archive.fanout cups)))

/-- Installing a prepared region recipe appends the recipe to the store and installs the resulting
    owner recipe. -/
theorem installPreparedRegionRecipeProgram_run {Input : Type} {bits : BitEncoding Input}
    (append : Program (FoldedOwnerRecipeStore × Input) FoldedOwnerRecipeStore (prodBitEncoding Store bits) Store)
    (input : Input) (old : NumberedFoldedReplayOwners) (cut : FoldedRegionPreparedCut) :
    (installPreparedRegionRecipeProgram append).run (input,old,cut) =
      installNumberedOwnerRecipeProgram.run (old,cut.2.1,append.run (cut.1.1.1,input),cut.1.2) := by
  simp only [installPreparedRegionRecipeProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run]

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ}
  (bank : CurrentBanks host Right Left) (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

/-- The program that commits the sealed region from the selected cut to the numbered replay owners,
    or reports failure. -/
def numberedRegionOwnerWriteProgram :
    Program NumberedRegionOwnerWriteInput (Option NumberedFoldedReplayOwners) numberedRegionOwnerWriteInputBits
        Reply := by
  let tail := prodBitEncoding Receipt Rows_numberedRegionOwnerWrite
  let old := projectFirst Numbered (prodBitEncoding Prepared tail)
  let cut := (projectFirst Prepared tail).comp (projectSecond Numbered (prodBitEncoding Prepared tail))
  let input := (projectSecond Prepared tail).comp (projectSecond Numbered (prodBitEncoding Prepared tail))
  let paid := (projectFirst Receipt Rows_numberedRegionOwnerWrite).comp input
  let rows := (projectSecond Receipt Rows_numberedRegionOwnerWrite).comp input
  let body := (projectSecond Forms Body_numberedRegionOwnerWrite).comp ((projectSecond Sites_numberedRegionOwnerWrite (prodBitEncoding Forms Body_numberedRegionOwnerWrite)).comp
    ((projectSecond Coeff (prodBitEncoding Sites_numberedRegionOwnerWrite (prodBitEncoding Forms Body_numberedRegionOwnerWrite))).comp cut))
  let check := (regionOwnerBankInputProgram bank right left).comp (paid.fanout (body.fanout rows))
  let write := installPreparedRegionRecipeProgram appendRegionOwnerRecipeProgram
  exact (bindOptionWithRetained write default).comp (check.fanout (old.fanout cut))

end SymPlGH.Record
