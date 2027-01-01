module

public import SymPlGH.Problem.Live.LiveFoldedOwners
public import SymPlGH.Problem.Folded.FoldedOwnerRecipeStep
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Install the live row of an appended folded owner
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2200

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_liveFoldedOwnerAppend := natBitEncoding
abbrev Indices_liveFoldedOwnerAppend := listBitEncoding N_liveFoldedOwnerAppend
abbrev Row_liveFoldedOwnerAppend := foldedOwnerVacuumRowBits
abbrev LiveFoldedOwnerAppend.Directory := listBitEncoding Row_liveFoldedOwnerAppend
open LiveFoldedOwnerAppend
abbrev LiveFoldedOwnerAppend.Recipe := foldedOwnerRecipeEntryBits
abbrev LiveFoldedOwnerAppend.Archive := foldedOwnerRecipeArchiveBits
abbrev LiveFoldedOwnerAppend.Sources := foldedOwnerSourceArchiveBits
abbrev LiveFoldedOwnerAppend.Store := foldedOwnerRecipeStoreBits
abbrev LiveFoldedOwnerAppend.Owners := liveFoldedOwnersBits
abbrev LiveFoldedOwnerAppend.Positions := prodBitEncoding Indices_liveFoldedOwnerAppend Directory

-- The same address test serves the live slots and coefficient handles.
/-- The polynomial-time program sending `(retired,i)` to `decide (i ∈ retired)`. -/
def retiredOwnerAddressProgram :
    Program (List ℕ × ℕ) Bool (prodBitEncoding Indices_liveFoldedOwnerAppend N_liveFoldedOwnerAppend) boolBitEncoding := by
  let address := projectSecond Indices_liveFoldedOwnerAppend N_liveFoldedOwnerAppend
  let addresses := projectFirst Indices_liveFoldedOwnerAppend N_liveFoldedOwnerAppend
  exact anyBoolFramedListProgram.comp ((retainedWordRow equal).comp (address.fanout addresses))

/-- The program decides whether `i` is among the retired positions. -/
theorem retiredOwnerAddressProgram_run (retired : List ℕ) (i : ℕ) :
    retiredOwnerAddressProgram.run (retired,i) = decide (i ∈ retired) := by
  simp only [retiredOwnerAddressProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,retainedWordRow_run,equal_run]
  apply Bool.eq_iff_iff.mpr
  rw [anyBoolFramedListProgram_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨value,found,rfl⟩
    obtain ⟨j,registered,same⟩ := List.mem_map.mp found
    have sameSite : i = j := of_decide_eq_true same
    simpa only [sameSite] using registered
  · intro registered
    exact ⟨true,List.mem_map.mpr ⟨i,registered,decide_eq_true rfl⟩,rfl⟩

def clearRetiredRowProgram {α : Type} (row : BitEncoding α) (vacant : α) :
    Program (List ℕ × (ℕ × α)) α (prodBitEncoding Indices_liveFoldedOwnerAppend (prodBitEncoding N_liveFoldedOwnerAppend row)) row := by
  let input := prodBitEncoding Indices_liveFoldedOwnerAppend (prodBitEncoding N_liveFoldedOwnerAppend row)
  let position := (projectFirst N_liveFoldedOwnerAppend row).comp (projectSecond Indices_liveFoldedOwnerAppend (prodBitEncoding N_liveFoldedOwnerAppend row))
  let old := (projectSecond N_liveFoldedOwnerAppend row).comp (projectSecond Indices_liveFoldedOwnerAppend (prodBitEncoding N_liveFoldedOwnerAppend row))
  let retired := retiredOwnerAddressProgram.comp
    ((projectFirst Indices_liveFoldedOwnerAppend (prodBitEncoding N_liveFoldedOwnerAppend row)).fanout position)
  exact (selectByBool row).comp (retired.fanout ((constant input row vacant).fanout old))

private theorem clearRetiredRowProgram_run {α : Type} (row : BitEncoding α) (vacant : α)
    (retired : List ℕ) (i : ℕ) (old : α) :
    (clearRetiredRowProgram row vacant).run (retired,i,old) = if i ∈ retired then vacant else old := by
  simp only [clearRetiredRowProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    retiredOwnerAddressProgram_run,selectByBool_run,constant_run,decide_eq_true_eq]

/-- Clear named indexed rows without changing any address. -/
def clearRetiredRowsProgram {α : Type} (row : BitEncoding α) (vacant : α) :
    Program (List ℕ × List α) (List α) (prodBitEncoding Indices_liveFoldedOwnerAppend (listBitEncoding row)) (listBitEncoding row) :=
  indexedRetainedWordRow (clearRetiredRowProgram row vacant)

/-- Clearing retired rows replaces each row at a retired position by `vacant` and keeps the others. -/
theorem clearRetiredRowsProgram_run {α : Type} (row : BitEncoding α) (vacant : α)
    (retired : List ℕ) (rows : List α) :
    (clearRetiredRowsProgram row vacant).run (retired,rows) =
      rows.mapIdx (fun i old => if i ∈ retired then vacant else old) := by
  simp only [clearRetiredRowsProgram,indexedRetainedWordRow_run,clearRetiredRowProgram_run]

/-- Clear the retired physical sites without changing any address. -/
def clearRetiredOwnerRowsProgram : Program (List ℕ × List FoldedOwnerVacuumRow)
    (List FoldedOwnerVacuumRow) Positions Directory :=
  clearRetiredRowsProgram Row_liveFoldedOwnerAppend (none,none)

/-- The clear program removes the rows of retired owners. -/
theorem clearRetiredOwnerRowsProgram_run (retired : List ℕ) (rows : List FoldedOwnerVacuumRow) :
    clearRetiredOwnerRowsProgram.run (retired,rows) =
      rows.mapIdx (fun i row => if i ∈ retired then (none,none) else row) :=
  clearRetiredRowsProgram_run Row_liveFoldedOwnerAppend (none,none) retired rows

abbrev Provenance := listBitEncoding foldedVacuumSourceBits
abbrev LiveFoldedOwnerAppend.SourceRows := prodBitEncoding Provenance Provenance
abbrev AfterHandles := prodBitEncoding Row_liveFoldedOwnerAppend SourceRows
abbrev AfterBody := prodBitEncoding Indices_liveFoldedOwnerAppend AfterHandles
abbrev AfterReceipt := prodBitEncoding foldedOwnerRecipeBodyBits AfterBody

def readFoldedOwnerVacua : Program FoldedOwnerRecipeEntry (Option FoldedOwnerVacuumRow)
    Recipe (optionBitEncoding Row_liveFoldedOwnerAppend) := by
  let suffix := projectSecond checkerboardReplayOpenFoldReceiptBits AfterReceipt
  let afterBody := (projectSecond foldedOwnerRecipeBodyBits AfterBody).comp suffix
  let slots := (projectFirst Row_liveFoldedOwnerAppend SourceRows).comp ((projectSecond Indices_liveFoldedOwnerAppend AfterHandles).comp afterBody)
  let regionBody := prodBitEncoding foldedRegionRecipeBodyBits AfterHandles
  let region := (projectFirst Row_liveFoldedOwnerAppend SourceRows).comp
    ((projectSecond foldedRegionRecipeBodyBits AfterHandles).comp
      (projectSecond (optionBitEncoding checkerboardReplayOpenFoldReceiptBits) regionBody))
  let detached := projectSecond blackLeafDetachedRecordRootBits Row_liveFoldedOwnerAppend
  let tag := optionSome Row_liveFoldedOwnerAppend
  let compound := twoWaySumProgram (tag.comp slots)
    (twoWaySumProgram (tag.comp region) (tag.comp detached))
  exact twoWaySumProgram (constant N_liveFoldedOwnerAppend (optionBitEncoding Row_liveFoldedOwnerAppend) none) compound

private theorem readFoldedOwnerVacua_run (row : FoldedOwnerRecipeEntry) :
    readFoldedOwnerVacua.run row = row.vacuum := by
  rcases row with _ | (_ | (_ | _)) <;> rfl

/-- The appended coefficient supplies its own occupied slot.
Earlier live sites keep their numbers. -/
def installLiveFoldedOwnerProgram : Program (FoldedOwnerRecipeStore × (List ℕ × List FoldedOwnerVacuumRow))
    (Option LiveFoldedOwners) (prodBitEncoding Store Positions) (optionBitEncoding Owners) := by
  let input := prodBitEncoding Store Positions
  let store := projectFirst Store Positions
  let recipes := (projectFirst Archive Sources).comp store
  let last := subtract.comp (((lengthFramedList Recipe).comp recipes).fanout (constant input N_liveFoldedOwnerAppend 1))
  let output := ((selectFramedListGetD Recipe (.inl 0)).comp (last.fanout recipes))
  let vacuum := readFoldedOwnerVacua.comp output
  let body := clearRetiredOwnerRowsProgram.comp (projectSecond Store Positions)
  let update := (appendSingletonFramedList Row_liveFoldedOwnerAppend).comp (swapProduct Row_liveFoldedOwnerAppend Directory)
  let live := (mapOptionWithRetained update (none,none)).comp (vacuum.fanout body)
  let slots := (mapOptionProgram (projectSecond Row_liveFoldedOwnerAppend Directory) ((none,none),[])).comp live
  let pair := (swapProduct Directory Store)
  let result := (mapOptionWithRetained pair []).comp (slots.fanout store)
  exact (mapOptionProgram (projectSecond Directory Owners) ([],(([],[]),[]))).comp result

/-- The install program installs the live row of an appended owner. -/
theorem installLiveFoldedOwnerProgram_run (store : FoldedOwnerRecipeStore) (retired : List ℕ)
    (rows : List FoldedOwnerVacuumRow) :
    installLiveFoldedOwnerProgram.run (store,retired,rows) =
      (store.1.getLast?.getD (.inl 0)).vacuum.map
        (fun row => (store,clearRetiredOwnerRowsProgram.run (retired,rows) ++ [row])) := by
  simp only [installLiveFoldedOwnerProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    mapOptionWithRetained_run,mapOptionProgram_run,Option.map_map,readFoldedOwnerVacua_run,
    appendSingletonFramedList_run,swapProduct_run,selectFramedListGetD_run,List.getLast?_eq_getElem?,
    lengthFramedList_run,subtract_run,constant_run]
  rcases store.1[store.1.length-1]?.getD (.inl 0) with _ | (_ | (_ | _)) <;> rfl

end SymPlGH.Record
