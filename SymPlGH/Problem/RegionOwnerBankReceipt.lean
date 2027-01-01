module

public import SymPlGH.Problem.RegionOwnerRecipe
public import SymPlGH.Problem.Folded.FoldedOwnerRecipeStep

/-!
# Bind a region recipe to the actual selected bank receipt
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2300

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

abbrev N_regionOwnerBankReceipt := natBitEncoding
abbrev B_regionOwnerBankReceipt := boolBitEncoding
abbrev Key_regionOwnerBankReceipt := optionBitEncoding N_regionOwnerBankReceipt
abbrev RegionOwnerBankReceipt.Receipt := checkerboardReplayOpenFoldReceiptBits
open RegionOwnerBankReceipt
abbrev Body_regionOwnerBankReceipt := foldedRegionRecipeBodyBits
abbrev RegionOwnerBankReceipt.Roster := listBitEncoding foldedVacuumSourceBits
abbrev Rows_regionOwnerBankReceipt := prodBitEncoding Roster Roster
abbrev RegionOwnerBankReceipt.Labels := prodBitEncoding Key_regionOwnerBankReceipt Key_regionOwnerBankReceipt
abbrev RegionOwnerBankReceipt.Result := optionBitEncoding regionOwnerRecipeInputBits

/-- The input of the region owner bank binding: the open fold receipt, the region recipe body and
    its vacuum sources. -/
abbrev RegionOwnerBankInput := CheckerboardReplayOpenFoldReceipt ×
  (FoldedRegionRecipeBody × (List FoldedVacuumSource × List FoldedVacuumSource))

/-- The bit encoding of `RegionOwnerBankInput`. -/
abbrev regionOwnerBankInputBits : BitEncoding RegionOwnerBankInput :=
  prodBitEncoding Receipt (prodBitEncoding Body_regionOwnerBankReceipt Rows_regionOwnerBankReceipt)

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ}
  (bank : CurrentBanks host Right Left) (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

attribute [local irreducible] CurrentBanks.gatherSlotsProgram sameOptionalNumberProgram

/-- Read the two gathered labels from the actual transported source
list and check the one printed by the paid move. -/
def regionOwnerBankInputProgram :
    Program RegionOwnerBankInput (Option RegionOwnerRecipeInput) regionOwnerBankInputBits Result := by
  let receipt := projectFirst Receipt (prodBitEncoding Body_regionOwnerBankReceipt Rows_regionOwnerBankReceipt)
  let payload := projectSecond Receipt (prodBitEncoding Body_regionOwnerBankReceipt Rows_regionOwnerBankReceipt)
  let body := (projectFirst Body_regionOwnerBankReceipt Rows_regionOwnerBankReceipt).comp payload
  let rows := (projectSecond Body_regionOwnerBankReceipt Rows_regionOwnerBankReceipt).comp payload
  let transported := (projectSecond Roster Roster).comp rows
  let slot := (projectSecond N_regionOwnerBankReceipt CurrentBanks.printedSlotBits).comp
    (projectSecond N_regionOwnerBankReceipt (prodBitEncoding N_regionOwnerBankReceipt CurrentBanks.printedSlotBits))
  let gathered := (bank.gatherSlotsProgram right left).comp ((mapFramedList slot).comp transported)
  let labels := (optionGetD Labels (none,none)).comp gathered
  let payment := (projectSecond (prodBitEncoding N_regionOwnerBankReceipt N_regionOwnerBankReceipt) (prodBitEncoding B_regionOwnerBankReceipt Key_regionOwnerBankReceipt)).comp receipt
  let chosen := (selectByBool Key_regionOwnerBankReceipt).comp (((projectFirst B_regionOwnerBankReceipt Key_regionOwnerBankReceipt).comp payment).fanout labels)
  let correct := sameOptionalNumberProgram.comp (chosen.fanout ((projectSecond B_regionOwnerBankReceipt Key_regionOwnerBankReceipt).comp payment))
  let valid := andBoolProgram.comp (((optionIsSome Labels).comp gathered).fanout correct)
  let issued := (optionSome regionOwnerRecipeInputBits).comp
    (receipt.fanout (body.fanout (rows.fanout labels)))
  exact (selectByBool Result).comp (valid.fanout (issued.fanout (constant regionOwnerBankInputBits Result none)))

end SymPlGH.Record
