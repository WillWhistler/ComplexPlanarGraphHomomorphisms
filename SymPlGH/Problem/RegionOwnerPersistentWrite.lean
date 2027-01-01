module

public import SymPlGH.Problem.Measured.MeasuredOwnerRecipeCharge

/-!
# Count a measured region after its physical cup births

The cup keys precede the one region coefficient. Every component
can use a newly inserted cup or an earlier saved coefficient.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2350

namespace SymPlGH.Record

open SymPlGH

private abbrev N := natBitEncoding
private abbrev Entry := foldedOwnerRecipeEntryBits
private abbrev Store := foldedOwnerRecipeStoreBits
private abbrev Catalogue := foldedOwnerCupCatalogueBits
private abbrev Roster := listBitEncoding foldedVacuumSourceBits

attribute [local irreducible] persistentFoldedSubdivisionCoefficientIndexProgram foldedSubdivisionWordRowsProgram

end SymPlGH.Record
