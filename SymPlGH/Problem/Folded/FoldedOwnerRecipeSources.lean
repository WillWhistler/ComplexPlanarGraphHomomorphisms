module

public import SymPlGH.Problem.Folded.FoldedInteriorVacuumRoster
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.Natural

/-!
# Number the surviving current of a folded owner

A single occupied source keeps its original address. A gather of
several currents allocates one address in the source archive and
records their ordered references.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

/-- Each source row records the ordered earlier owner and source names. -/
abbrev FoldedOwnerSourceArchive := List (List FoldedVacuumSource)

/-- The bit encoding of `FoldedOwnerSourceArchive`. -/
abbrev foldedOwnerSourceArchiveBits : BitEncoding FoldedOwnerSourceArchive :=
  listBitEncoding (listBitEncoding foldedVacuumSourceBits)

abbrev N_foldedOwnerRecipeSources := natBitEncoding
abbrev B_foldedOwnerRecipeSources := boolBitEncoding
abbrev FoldedOwnerRecipeSources.O := optionBitEncoding N_foldedOwnerRecipeSources
open FoldedOwnerRecipeSources
abbrev FoldedOwnerRecipeSources.S := foldedVacuumSourceBits
abbrev FoldedOwnerRecipeSources.SS := listBitEncoding S
abbrev FoldedOwnerRecipeSources.R := foldedOwnerSourceArchiveBits
abbrev FoldedOwnerRecipeSources.A := prodBitEncoding N_foldedOwnerRecipeSources N_foldedOwnerRecipeSources

/-- The bit encoding of `Option (ℕ × ℕ) × FoldedOwnerSourceArchive`. -/
abbrev foldedRetainedSourceBits : BitEncoding (Option (ℕ × ℕ) × FoldedOwnerSourceArchive) :=
  prodBitEncoding (optionBitEncoding A) R

/-- Which original source rows remain on the opposite shore. -/
def foldedOppositeSourcesProgram : Program (Bool × List FoldedVacuumSource) (List FoldedVacuumSource)
    (prodBitEncoding B_foldedOwnerRecipeSources SS) SS := by
  let side := (projectFirst B_foldedOwnerRecipeSources O).comp
    ((projectSecond N_foldedOwnerRecipeSources CurrentBanks.printedSlotBits).comp
      (projectSecond N_foldedOwnerRecipeSources (prodBitEncoding N_foldedOwnerRecipeSources CurrentBanks.printedSlotBits)))
  let left := filterFramedList ((ofFiniteDomain B_foldedOwnerRecipeSources B_foldedOwnerRecipeSources not).comp side)
  let right := filterFramedList side
  let rows := projectSecond B_foldedOwnerRecipeSources SS
  exact (selectByBool SS).comp ((projectFirst B_foldedOwnerRecipeSources SS).fanout ((left.comp rows).fanout (right.comp rows)))

/-- The opposite sources program keeps the source rows whose side differs from the given side. -/
theorem foldedOppositeSourcesProgram_run (side : Bool) (rows : List FoldedVacuumSource) :
    foldedOppositeSourcesProgram.run (side,rows) = rows.filter (fun row => row.2.2.1 != side) := by
  simp only [foldedOppositeSourcesProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    selectByBool_run,filterFramedList_run]
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    apply congrArg (fun keep => rows.filter keep)
    funext row
    simp

abbrev FoldedOwnerRecipeSources.Sources := prodBitEncoding O SS
abbrev FoldedOwnerRecipeSources.Input := prodBitEncoding Sources R

/-- Retain the address of one source, or append exactly one
directory row for the ordered sources of a gathered current. -/
def foldedRetainedSourceProgram :
    Program ((Option ℕ × List FoldedVacuumSource) × FoldedOwnerSourceArchive)
      (Option (ℕ × ℕ) × FoldedOwnerSourceArchive) Input foldedRetainedSourceBits := by
  let source := projectFirst Sources R
  let charge := (projectFirst O SS).comp source
  let rows := (projectSecond O SS).comp source
  let archive := projectSecond Sources R
  let amount := (lengthFramedList S).comp rows
  let singleton := equal.comp (amount.fanout (constant Input N_foldedOwnerRecipeSources 1))
  let multiple := lessThan.comp ((constant Input N_foldedOwnerRecipeSources 1).fanout amount)
  let occupied := lessThan.comp ((constant Input N_foldedOwnerRecipeSources 0).fanout amount)
  let head := (selectFramedListGetD S (0,0,false,none)).comp ((constant Input N_foldedOwnerRecipeSources 0).fanout rows)
  let oldName := ((projectFirst N_foldedOwnerRecipeSources CurrentBanks.printedSlotBits).comp
    (projectSecond N_foldedOwnerRecipeSources (prodBitEncoding N_foldedOwnerRecipeSources CurrentBanks.printedSlotBits))).comp head
  let freshName := (lengthFramedList SS).comp archive
  let name := (selectByBool N_foldedOwnerRecipeSources).comp (singleton.fanout (oldName.fanout freshName))
  let numbered := (mapOptionWithRetained (swapProduct N_foldedOwnerRecipeSources N_foldedOwnerRecipeSources) 0).comp (charge.fanout name)
  let names := (mapOptionProgram (projectSecond N_foldedOwnerRecipeSources A) (0,(0,0))).comp numbered
  let present := (selectByBool (optionBitEncoding A)).comp (occupied.fanout
    (names.fanout (constant Input (optionBitEncoding A) none)))
  let appended := (appendSingletonFramedList SS).comp (archive.fanout rows)
  let changed := andBoolProgram.comp (((optionIsSome N_foldedOwnerRecipeSources).comp charge).fanout multiple)
  let next := (selectByBool R).comp (changed.fanout (appended.fanout archive))
  exact present.fanout next

/-- The exact allocation rule is determined by the actual ordered
source list and the fixed bank's gathered numeral. -/
theorem foldedRetainedSourceProgram_run (charge : Option ℕ) (rows : List FoldedVacuumSource)
    (archive : FoldedOwnerSourceArchive) :
    foldedRetainedSourceProgram.run ((charge,rows),archive) =
      match charge,rows with
      | some label,[source] => (some (source.2.1,label),archive)
      | some label,_ :: _ :: _ => (some (archive.length,label),archive ++ [rows])
      | _,_ => (none,archive) := by
  simp only [foldedRetainedSourceProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    lessThan_run,equal_run,selectFramedListGetD_run,lengthFramedList_run,constant_run,selectByBool_run,
    mapOptionWithRetained_run,mapOptionProgram_run,Option.map_map,swapProduct_run,optionIsSome_run,
    andBoolProgram_run,appendSingletonFramedList_run]
  rcases rows with _ | ⟨entry,_ | ⟨next,tail⟩⟩ <;> cases charge <;> simp

end SymPlGH.Record
