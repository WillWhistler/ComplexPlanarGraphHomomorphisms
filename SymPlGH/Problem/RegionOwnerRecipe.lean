module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeArchive

/-!
# Append the ordered components of a paid fold
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2100

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_regionOwnerRecipe := natBitEncoding
abbrev B_regionOwnerRecipe := boolBitEncoding
abbrev Key_regionOwnerRecipe := optionBitEncoding N_regionOwnerRecipe
abbrev RegionOwnerRecipe.Slot := optionBitEncoding (prodBitEncoding N_regionOwnerRecipe N_regionOwnerRecipe)
open RegionOwnerRecipe
abbrev RegionOwnerRecipe.Receipt := checkerboardReplayOpenFoldReceiptBits
abbrev Body_regionOwnerRecipe := foldedRegionRecipeBodyBits
abbrev RegionOwnerRecipe.Roster := listBitEncoding foldedVacuumSourceBits
abbrev RegionOwnerRecipe.Labels := prodBitEncoding Key_regionOwnerRecipe Key_regionOwnerRecipe
abbrev Rows_regionOwnerRecipe := prodBitEncoding Roster Roster
abbrev RegionOwnerRecipe.Sources := foldedOwnerSourceArchiveBits
abbrev RegionOwnerRecipe.Archive := foldedOwnerRecipeArchiveBits
abbrev Entry_regionOwnerRecipe := foldedOwnerRecipeEntryBits
abbrev RegionOwnerRecipe.Store := foldedOwnerRecipeStoreBits

/-- The sealed region and gathered keys are read with the full ordered
source rosters before and after transport. -/
abbrev RegionOwnerRecipeInput :=
  CheckerboardReplayOpenFoldReceipt × (FoldedRegionRecipeBody ×
    ((List FoldedVacuumSource × List FoldedVacuumSource) × (Option ℕ × Option ℕ)))

/-- The bit encoding of `RegionOwnerRecipeInput`. -/
abbrev regionOwnerRecipeInputBits : BitEncoding RegionOwnerRecipeInput :=
  prodBitEncoding Receipt (prodBitEncoding Body_regionOwnerRecipe (prodBitEncoding Rows_regionOwnerRecipe Labels))

attribute [local irreducible] foldedOppositeSourcesProgram foldedRetainedSourceProgram

/-- The polynomial-time program sending `(store,input)` to `appendRegionOwnerRecipe store input`. -/
def appendRegionOwnerRecipeProgram : Program (FoldedOwnerRecipeStore × RegionOwnerRecipeInput)
    FoldedOwnerRecipeStore (prodBitEncoding Store regionOwnerRecipeInputBits) Store := by
  let bits := prodBitEncoding Store regionOwnerRecipeInputBits
  let args := projectSecond Store regionOwnerRecipeInputBits
  let store := projectFirst Store regionOwnerRecipeInputBits
  let receipt := (projectFirst Receipt (prodBitEncoding Body_regionOwnerRecipe (prodBitEncoding Rows_regionOwnerRecipe Labels))).comp args
  let tail := (projectSecond Receipt (prodBitEncoding Body_regionOwnerRecipe (prodBitEncoding Rows_regionOwnerRecipe Labels))).comp args
  let body := (projectFirst Body_regionOwnerRecipe (prodBitEncoding Rows_regionOwnerRecipe Labels)).comp tail
  let rest := (projectSecond Body_regionOwnerRecipe (prodBitEncoding Rows_regionOwnerRecipe Labels)).comp tail
  let rows := (projectFirst Rows_regionOwnerRecipe Labels).comp rest
  let original := (projectFirst Roster Roster).comp rows
  let transported := (projectSecond Roster Roster).comp rows
  let keys := (projectSecond Rows_regionOwnerRecipe Labels).comp rest
  let shore := (projectFirst B_regionOwnerRecipe Key_regionOwnerRecipe).comp ((projectSecond (prodBitEncoding N_regionOwnerRecipe N_regionOwnerRecipe) (prodBitEncoding B_regionOwnerRecipe Key_regionOwnerRecipe)).comp receipt)
  let selected := (selectByBool Key_regionOwnerRecipe).comp (shore.fanout ((swapProduct Key_regionOwnerRecipe Key_regionOwnerRecipe).comp keys))
  let preserved := foldedOppositeSourcesProgram.comp (shore.fanout original)
  let allocation := foldedRetainedSourceProgram.comp
    ((selected.fanout preserved).fanout ((projectSecond Archive Sources).comp store))
  let one := (projectFirst Slot Sources).comp allocation
  let vacant := constant bits Slot none
  let live := (selectByBool foldedOwnerVacuumRowBits).comp
    (shore.fanout ((vacant.fanout one).fanout (one.fanout vacant)))
  let row := ((optionSome Receipt).comp receipt).fanout (body.fanout (live.fanout (preserved.fanout transported)))
  let region := (sumInl foldedRegionOwnerRecipeRowBits detachedOwnerRecipeRowBits).comp row
  let written := (sumInr N_regionOwnerRecipe foldedOwnerRecipeBodyEntryBits).comp
    ((sumInr foldedOwnerRecipeRowBits (sumBitEncoding foldedRegionOwnerRecipeRowBits detachedOwnerRecipeRowBits)).comp
        region)
  let archive := (appendSingletonFramedList Entry_regionOwnerRecipe).comp (((projectFirst Archive Sources).comp store).fanout written)
  exact archive.fanout ((projectSecond Slot Sources).comp allocation)

end SymPlGH.Record
