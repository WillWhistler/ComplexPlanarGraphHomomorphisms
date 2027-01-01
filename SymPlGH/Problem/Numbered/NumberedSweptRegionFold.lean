module

public import SymPlGH.Problem.Numbered.NumberedSweptRegionOwnerWrite
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Sweep the numbered regions in their measured order

Each command seals its body on the current owner directory. The
archive written by one region is therefore the input to the next.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open CategoryTheory MonoidalCategory

/-- One command of the swept region fold: the measured cut together with its vacuum sources and
    rows. -/
abbrev NumberedSweptRegionCommand :=
  FoldedRegionMeasuredCut × (List FoldedVacuumSource × List FoldedVacuumSource)

abbrev Owner_numberedSweptRegionFold := numberedFoldedReplayOwnersBits
abbrev NumberedSweptRegionFold.Prepared := foldedRegionPreparedCutBits
open NumberedSweptRegionFold
abbrev NumberedSweptRegionFold.Measured := foldedRegionMeasuredCutBits
abbrev NumberedSweptRegionFold.Roster := listBitEncoding foldedVacuumSourceBits
abbrev Rows_numberedSweptRegionFold := prodBitEncoding Roster Roster
abbrev NumberedSweptRegionFold.Reply := optionBitEncoding Owner_numberedSweptRegionFold
private abbrev Cap := unaryNatBitEncoding

/-- The bit encoding of `NumberedSweptRegionCommand`, as pairs of `Measured` and `Rows`. -/
abbrev numberedSweptRegionCommandBits : BitEncoding NumberedSweptRegionCommand :=
  prodBitEncoding Measured Rows_numberedSweptRegionFold

abbrev NumberedSweptRegionFold.Command := numberedSweptRegionCommandBits
abbrev Input_numberedSweptRegionFold := prodBitEncoding Owner_numberedSweptRegionFold Command
private abbrev Commands := listBitEncoding Command

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ}
  (bank : CurrentBanks host Right Left) (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

attribute [local irreducible] foldedRegionPrepareCutProgram numberedSweptRegionOwnerWriteProgram

section Body

variable {Body : Type} (bodyBits : BitEncoding Body)
  (prepare : Program (NumberedFoldedReplayOwners × Body) (Option FoldedRegionPreparedCut)
    (prodBitEncoding Owner_numberedSweptRegionFold bodyBits) (optionBitEncoding Prepared))

local notation "BodyCommand" => prodBitEncoding bodyBits Rows_numberedSweptRegionFold
local notation "BodyInput" => prodBitEncoding Owner_numberedSweptRegionFold (BodyCommand)
local notation "Batch" => listBitEncoding (BodyCommand)

set_option maxRecDepth 2200 in
/-- Install the issued region on the same owner directory that was
used for its body and signed cup window. -/
def numberedSweptRegionOwnerStepFromBodyProgram :
    Program (NumberedFoldedReplayOwners × (Body × (List FoldedVacuumSource × List FoldedVacuumSource)))
      (Option NumberedFoldedReplayOwners) (BodyInput) Reply := by
  let old := projectFirst Owner_numberedSweptRegionFold (BodyCommand)
  let command := projectSecond Owner_numberedSweptRegionFold (BodyCommand)
  let body := (projectFirst bodyBits Rows_numberedSweptRegionFold).comp command
  let sources := (projectSecond bodyBits Rows_numberedSweptRegionFold).comp command
  let sealed := prepare.comp (old.fanout body)
  let cut := projectFirst Prepared (prodBitEncoding Owner_numberedSweptRegionFold Rows_numberedSweptRegionFold)
  let previous := projectSecond Prepared (prodBitEncoding Owner_numberedSweptRegionFold Rows_numberedSweptRegionFold)
  let write := (numberedSweptRegionOwnerWriteProgram bank right left).comp
    (((projectFirst Owner_numberedSweptRegionFold Rows_numberedSweptRegionFold).comp previous).fanout (cut.fanout ((projectSecond Owner_numberedSweptRegionFold Rows_numberedSweptRegionFold).comp previous)))
  exact (bindOptionWithRetained write default).comp (sealed.fanout (old.fanout sources))

set_option maxRecDepth 2200 in
/-- The owner step prepares the cut from the body and then writes the region owner. -/
theorem numberedSweptRegionOwnerStepFromBodyProgram_run (old : NumberedFoldedReplayOwners)
    (body : Body) (sources : List FoldedVacuumSource × List FoldedVacuumSource) :
    (numberedSweptRegionOwnerStepFromBodyProgram bank right left bodyBits prepare).run (old,body,sources) =
      (prepare.run (old, body)).bind (fun cut => (numberedSweptRegionOwnerWriteProgram bank right left).run
          (old, cut, sources)) := by
  simp only [numberedSweptRegionOwnerStepFromBodyProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,bindOptionWithRetained_run]

end Body

/-- The program performing one swept region step on the numbered replay owners, or reporting
    failure. -/
def numberedSweptRegionOwnerStepProgram :
    Program (NumberedFoldedReplayOwners × NumberedSweptRegionCommand)
      (Option NumberedFoldedReplayOwners) Input_numberedSweptRegionFold Reply :=
  numberedSweptRegionOwnerStepFromBodyProgram bank right left Measured foldedRegionPrepareCutProgram

/-- The owner step program sweeps one command of the numbered region. -/
theorem numberedSweptRegionOwnerStepProgram_run (old : NumberedFoldedReplayOwners)
    (cmd : NumberedSweptRegionCommand) :
    (numberedSweptRegionOwnerStepProgram bank right left).run (old,cmd) =
      (foldedRegionPrepareCutProgram.run (old,cmd.1)).bind
        (fun cut => (numberedSweptRegionOwnerWriteProgram bank right left).run (old,cut,cmd.2)) :=
  numberedSweptRegionOwnerStepFromBodyProgram_run bank right left Measured foldedRegionPrepareCutProgram old cmd.1 cmd.2

/-- The carried state stops updating at the first failed region. -/
def numberedSweptRegionOwnerThreadProgram :
    Program (Option NumberedFoldedReplayOwners × NumberedSweptRegionCommand)
      (Option NumberedFoldedReplayOwners) (prodBitEncoding Reply Command) Reply :=
  bindOptionWithRetained (numberedSweptRegionOwnerStepProgram bank right left) default

attribute [local irreducible] numberedSweptRegionOwnerThreadProgram

local notation "RowWrite" => bindOptionWithRetained
  (numberedSweptRegionOwnerStepFromBodyProgram bank right left foldedRegionNumberedCutBits
      foldedRegionPrepareNumberedCutProgram)
  default

end SymPlGH.Record
