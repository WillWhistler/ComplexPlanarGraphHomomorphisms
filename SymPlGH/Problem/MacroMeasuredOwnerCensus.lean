module

public import SymPlGH.Problem.MacroOwnerCensus
public import SymPlGH.Problem.Checkerboard.CheckerboardMacroRegionPrepare
public import SymPlGH.Problem.Numbered.NumberedSweptRegionOwnerWrite
public import SymPlGH.Problem.Checkerboard.CheckerboardMacroReplayWrite

/-!
# Retire coefficient owners on the actual measured side of a macro cut
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage SymPlGH.TwoSorted

private theorem macro_owner_keys_length (layout : CheckerboardMacroPlacement) :
    (checkerboardMacroRimOwnerKeysProgram.run layout).length = layout.1.length := by
  simp only [checkerboardMacroRimOwnerKeysProgram,Program.comp_run,projectFirst_run,mapFramedList_run,List.length_map]

namespace CheckerboardMacroPlacement.ActiveOwnerCensus

variable {layout : CheckerboardMacroPlacement} {old : NumberedFoldedReplayOwners}
  (census : layout.ActiveOwnerCensus old)

include census

/-- If the owner key at a site is `key`, then `some key` first occurs in the rim owner key census
    at that site. -/
theorem siteIndex {site key : ℕ} (read : layout.ownerKeyAt site = some key) :
    (checkerboardMacroRimOwnerKeysProgram.run layout).idxOf (some key) = site := by
  let names := checkerboardMacroRimOwnerKeysProgram.run layout
  let index := names.idxOf (some key)
  have atSite : names[site]? = some (some key) :=
    (checkerboardMacroRimOwnerKeysProgram_atSite layout site (CheckerboardMacroPlacement.ownerKeyAt_lt read)).trans
        (congrArg some read)
  have fits : index < names.length := List.idxOf_lt_length_iff.mpr (List.mem_of_getElem? atSite)
  have atIndex : names[index]? = some (some key) := by
    rw [List.getElem?_eq_getElem fits]
    exact congrArg some (List.getElem_idxOf fits)
  have printed := checkerboardMacroRimOwnerKeysProgram_atSite layout index ((macro_owner_keys_length layout) ▸ fits)
  exact census.once (Option.some.inj (printed.symm.trans atIndex)) read

attribute [local irreducible] foldedRegionPrepareNumberedCutProgram foldedRegionPrepareFromRowsProgram
  checkerboardMacroPrepareRegionProgram

end CheckerboardMacroPlacement.ActiveOwnerCensus

end SymPlGH.Record
