module

public import SymPlGH.Problem.Folded.FoldedOwnerPersistentClock

/-!
# Charge a written region or detached completion

Each charged coefficient is an actual archive suffix. Component words
and column roots stay in shared tables, so every copied reference is
charged once.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2250

namespace SymPlGH.Record

open SymPlGH

private abbrev Store := foldedOwnerRecipeStoreBits
private abbrev Entry := foldedOwnerRecipeEntryBits
private abbrev Source := listBitEncoding foldedVacuumSourceBits

end SymPlGH.Record
