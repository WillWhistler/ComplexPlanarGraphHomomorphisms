module

public import SymPlGH.Problem.Terminal.TerminalFoldedCoefficientKeys
public import SymPlGH.Problem.Terminal.TerminalFoldedRecipeReferences
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Assemble a shared terminal coefficient record

Retired regions and detached coefficients remain available at their
immutable addresses. The live vector is in original numbered site order.
Both open and closed region cells keep their earlier references.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2650

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- One resolved row per archive index, unchanged source provenance,
and the live roots in their old physical order. -/
abbrev TerminalFoldedCoefficientRecord :=
  List (Option TerminalFoldedRecipe) × (FoldedOwnerSourceArchive × List ℕ)

abbrev N_terminalFoldedCoefficientRecord := natBitEncoding
abbrev B_terminalFoldedCoefficientRecord := boolBitEncoding
abbrev TerminalTerminalFoldedCoefficientRecord.Addresses := listBitEncoding N_terminalFoldedCoefficientRecord
open TerminalTerminalFoldedCoefficientRecord
abbrev TerminalTerminalFoldedCoefficientRecord.Catalogue := prodBitEncoding N_terminalFoldedCoefficientRecord (listBitEncoding (optionBitEncoding foldedSubdivisionCupWordsBits))
private abbrev Coefficients := foldedSubdivisionCoefficientIndexBits
abbrev Entry_terminalFoldedCoefficientRecord := foldedOwnerRecipeEntryBits
abbrev TerminalTerminalFoldedCoefficientRecord.Archive := foldedOwnerRecipeArchiveBits
abbrev TerminalTerminalFoldedCoefficientRecord.Store := foldedOwnerRecipeStoreBits
abbrev TerminalTerminalFoldedCoefficientRecord.Sources := foldedOwnerSourceArchiveBits
abbrev TerminalTerminalFoldedCoefficientRecord.Old := numberedFoldedReplayOwnersBits
abbrev TerminalTerminalFoldedCoefficientRecord.Recipe := optionBitEncoding terminalFoldedRecipeBits
abbrev TerminalTerminalFoldedCoefficientRecord.Directory := listBitEncoding Recipe
abbrev Limit := prodBitEncoding Directory N_terminalFoldedCoefficientRecord
abbrev AddressRead := prodBitEncoding Limit N_terminalFoldedCoefficientRecord
abbrev ByRow := prodBitEncoding Directory (prodBitEncoding N_terminalFoldedCoefficientRecord Entry_terminalFoldedCoefficientRecord)
abbrev TerminalTerminalFoldedCoefficientRecord.Check := prodBitEncoding Directory (prodBitEncoding Archive Addresses)

/-- The bit encoding of `TerminalFoldedCoefficientRecord`. -/
abbrev terminalFoldedCoefficientRecordBits : BitEncoding TerminalFoldedCoefficientRecord :=
  prodBitEncoding Directory (prodBitEncoding Sources Addresses)

abbrev RecordBits := terminalFoldedCoefficientRecordBits
abbrev TerminalTerminalFoldedCoefficientRecord.Reply := optionBitEncoding RecordBits

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "WordTape" => prodBitEncoding N_terminalFoldedCoefficientRecord (Registry)
local notation "Context" => prodBitEncoding Catalogue (WordTape)
local notation "Input" => prodBitEncoding Old (WordTape)

def terminalCoefficientStoreProgram :
    Program NumberedFoldedReplayOwners FoldedOwnerRecipeStore Old Store := by
  let current := projectFirst liveFoldedReplayOwnersBits Addresses
  let state := (projectFirst liveFoldedOwnersBits liveFoldedCoefficientIndexBits).comp current
  exact (projectFirst Store (listBitEncoding foldedOwnerVacuumRowBits)).comp state

/-- Bind every archive row once. A vacant cup retains its position. -/
def terminalFoldedRecipeDirectoryProgram (column : Fin cols) :
    Program (NumberedFoldedReplayOwners × (ℕ × WordOwnerRegistry Kind a w cols))
      (List (Option TerminalFoldedRecipe)) (Input) Directory := by
  let entered := projectFirst Old (WordTape)
  let extra := (projectSecond liveFoldedOwnersBits liveFoldedCoefficientIndexBits).comp
    ((projectFirst liveFoldedReplayOwnersBits Addresses).comp entered)
  let catalogue := (projectSecond (listBitEncoding (optionBitEncoding N_terminalFoldedCoefficientRecord)) Catalogue).comp extra
  let rows := (projectFirst Archive Sources).comp (terminalCoefficientStoreProgram.comp entered)
  let read := (terminalFoldedRecipeProgram kindBits column).comp (swapProduct (Context) Entry_terminalFoldedCoefficientRecord)
  exact (retainedWordRow read).comp ((catalogue.fanout (projectSecond Old (WordTape))).fanout rows)

/-- Running `terminalFoldedRecipeDirectoryProgram` on `(old,n,registry)` returns `old.1.1.1.1.map
    (terminalFoldedRecipe old.1.2.2 n registry)`. -/
theorem terminalFoldedRecipeDirectoryProgram_run (column : Fin cols)
    (old : NumberedFoldedReplayOwners) (n : ℕ) (registry : WordOwnerRegistry Kind a w cols) :
    (terminalFoldedRecipeDirectoryProgram kindBits column).run (old,n,registry) =
      old.1.1.1.1.map (terminalFoldedRecipe old.1.2.2 n registry) := by
  simp only [terminalFoldedRecipeDirectoryProgram,terminalCoefficientStoreProgram,Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, retainedWordRow_run, swapProduct_run,
        terminalFoldedRecipeProgram_run]

private def availableEarlier (directory : List (Option TerminalFoldedRecipe)) (limit address : ℕ) : Bool :=
  (decide (address < limit)) && (directory[address]?.getD none).isSome

def availableEarlierProgram :
    Program ((List (Option TerminalFoldedRecipe) × ℕ) × ℕ) Bool AddressRead B_terminalFoldedCoefficientRecord := by
  let input := projectFirst Limit N_terminalFoldedCoefficientRecord
  let address := projectSecond Limit N_terminalFoldedCoefficientRecord
  let before := lessThan.comp (address.fanout ((projectSecond Directory N_terminalFoldedCoefficientRecord).comp input))
  let row := (selectFramedListGetD Recipe none).comp (address.fanout ((projectFirst Directory N_terminalFoldedCoefficientRecord).comp input))
  exact andBoolProgram.comp (before.fanout ((optionIsSome terminalFoldedRecipeBits).comp row))

private theorem availableEarlierProgram_run (directory : List (Option TerminalFoldedRecipe)) (limit address : ℕ) :
    availableEarlierProgram.run ((directory,limit),address) = availableEarlier directory limit address := rfl

def availableEarlierListProgram :
    Program ((List (Option TerminalFoldedRecipe) × ℕ) × List ℕ) Bool (prodBitEncoding Limit Addresses) B_terminalFoldedCoefficientRecord :=
  allBoolFramedListProgram.comp (retainedWordRow availableEarlierProgram)

private theorem availableEarlierListProgram_run (directory : List (Option TerminalFoldedRecipe))
    (limit : ℕ) (addresses : List ℕ) :
    availableEarlierListProgram.run ((directory,limit),addresses) = true ↔
      ∀ i ∈ addresses, i < limit ∧ ∃ row, directory[i]? = some (some row) := by
  rw [availableEarlierListProgram,Program.comp_run,retainedWordRow_run,
    allBoolFramedListProgram_eq_true_iff,List.forall_mem_map]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hit
  rw [availableEarlierProgram_run]
  unfold availableEarlier
  cases row : directory[i]? with
  | none => simp
  | some value => cases value <;> simp

def terminalFoldedCheckRowProgram :
    Program (List (Option TerminalFoldedRecipe) × (ℕ × FoldedOwnerRecipeEntry)) Bool ByRow B_terminalFoldedCoefficientRecord := by
  let entry := projectSecond Directory (prodBitEncoding N_terminalFoldedCoefficientRecord Entry_terminalFoldedCoefficientRecord)
  let limit := (projectFirst Directory (prodBitEncoding N_terminalFoldedCoefficientRecord Entry_terminalFoldedCoefficientRecord)).fanout ((projectFirst N_terminalFoldedCoefficientRecord Entry_terminalFoldedCoefficientRecord).comp entry)
  let reads := terminalFoldedCoefficientReferencesProgram.comp ((projectSecond N_terminalFoldedCoefficientRecord Entry_terminalFoldedCoefficientRecord).comp entry)
  exact availableEarlierListProgram.comp (limit.fanout reads)

private theorem terminalFoldedCheckRowProgram_run (directory : List (Option TerminalFoldedRecipe))
    (i : ℕ) (entry : FoldedOwnerRecipeEntry) :
    terminalFoldedCheckRowProgram.run (directory,i,entry) = true ↔
      ∀ child ∈ entry.coefficientReferences, child < i ∧ ∃ row, directory[child]? = some (some row) := by
  simp only [terminalFoldedCheckRowProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    terminalFoldedCoefficientReferencesProgram_run,availableEarlierListProgram_run]

/-- Both the live roots and the earlier compound-child reads must
name occupied resolved rows. Unused vacant cup indices are harmless. -/
def ValidTerminalFoldedReferences (directory : List (Option TerminalFoldedRecipe))
    (original : List FoldedOwnerRecipeEntry) (roots : List ℕ) : Prop :=
  (∀ (i : ℕ) (entry : FoldedOwnerRecipeEntry), original[i]? = some entry →
    ∀ child ∈ entry.coefficientReferences, child < i ∧ ∃ row, directory[child]? = some (some row)) ∧
  (∀ handle ∈ roots, ∃ row, directory[handle]? = some (some row))

def terminalFoldedCheckReferencesProgram :
    Program (List (Option TerminalFoldedRecipe) × (List FoldedOwnerRecipeEntry × List ℕ)) Bool Check B_terminalFoldedCoefficientRecord := by
  let directory := projectFirst Directory (prodBitEncoding Archive Addresses)
  let request := projectSecond Directory (prodBitEncoding Archive Addresses)
  let parents := (projectFirst Archive Addresses).comp request
  let roots := (projectSecond Archive Addresses).comp request
  let refs := allBoolFramedListProgram.comp
    ((indexedRetainedWordRow terminalFoldedCheckRowProgram).comp (directory.fanout parents))
  let found := availableEarlierListProgram.comp
    ((directory.fanout ((lengthFramedList Recipe).comp directory)).fanout roots)
  exact andBoolProgram.comp (refs.fanout found)

private theorem terminalFoldedCheckReferencesProgram_run
    (directory : List (Option TerminalFoldedRecipe)) (original : List FoldedOwnerRecipeEntry) (roots : List ℕ) :
    terminalFoldedCheckReferencesProgram.run (directory,original,roots) = true ↔
      ValidTerminalFoldedReferences directory original roots := by
  simp only [terminalFoldedCheckReferencesProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,indexedRetainedWordRow_run,lengthFramedList_run,andBoolProgram_run,Bool.and_eq_true,
    availableEarlierListProgram_run,allBoolFramedListProgram_eq_true_iff,ValidTerminalFoldedReferences]
  apply and_congr
  · constructor
    · intro reads index entry found
      apply (terminalFoldedCheckRowProgram_run directory index entry).mp
      apply reads
      apply List.mem_iff_getElem?.mpr
      exact ⟨index,by simp only [List.getElem?_mapIdx,found,Option.map_some]⟩
    · intro refs accepted present
      obtain ⟨index,atIndex⟩ := List.mem_iff_getElem?.mp present
      rw [List.getElem?_mapIdx] at atIndex
      obtain ⟨entry,found,rfl⟩ := Option.map_eq_some_iff.mp atIndex
      exact (terminalFoldedCheckRowProgram_run directory index entry).mpr (refs index entry found)
  · constructor
    · exact fun reads handle listed => (reads handle listed).2
    · intro reads handle listed
      obtain ⟨row,found⟩ := reads handle listed
      exact ⟨(List.getElem?_eq_some_iff.mp found).1,row,found⟩

/-- The program that assembles the shared terminal coefficient record of a column, or reports
    failure. -/
def terminalFoldedCoefficientRecordProgram (column : Fin cols) :
    Program (NumberedFoldedReplayOwners × (ℕ × WordOwnerRegistry Kind a w cols))
      (Option TerminalFoldedCoefficientRecord) (Input) Reply := by
  let entered := projectFirst Old (WordTape)
  let roots := terminalFoldedCoefficientKeysProgram.comp entered
  let scan := prodBitEncoding Addresses (Input)
  let live := projectFirst Addresses (Input)
  let read := projectSecond Addresses (Input)
  let rows := (terminalFoldedRecipeDirectoryProgram kindBits column).comp read
  let store := terminalCoefficientStoreProgram.comp (entered.comp read)
  let refs := ((projectFirst Archive Sources).comp store).fanout live
  let valid := terminalFoldedCheckReferencesProgram.comp (rows.fanout refs)
  let output := rows.fanout (((projectSecond Archive Sources).comp store).fanout live)
  let finish := (selectByBool Reply).comp
    (valid.fanout (((optionSome RecordBits).comp output).fanout (constant scan Reply none)))
  exact (bindOptionWithRetained finish []).comp (roots.fanout (Program.identity (Input)))

/-- The coefficient record program assembles the recipe directory. -/
theorem terminalFoldedCoefficientRecordProgram_run (column : Fin cols) (old : NumberedFoldedReplayOwners)
    (n : ℕ) (registry : WordOwnerRegistry Kind a w cols) :
    let rows := (terminalFoldedRecipeDirectoryProgram kindBits column).run (old,n,registry)
    (terminalFoldedCoefficientRecordProgram kindBits column).run (old,n,registry) =
      (terminalFoldedCoefficientKeysProgram.run old).bind (fun roots =>
        if terminalFoldedCheckReferencesProgram.run (rows,old.1.1.1.1,roots)
        then some (rows,old.1.1.1.2,roots) else none) := by
  simp only [terminalFoldedCoefficientRecordProgram,terminalCoefficientStoreProgram,Program.comp_run,
    Program.fanout_run,projectFirst_run,projectSecond_run,Program.identity_run,bindOptionWithRetained_run,
    selectByBool_run,optionSome_run,constant_run]

/-- A successful lowering produces the exact chronological
directory and checks every dependency, keeping live root positions. -/
theorem terminalFoldedCoefficientRecordProgram_success (column : Fin cols) (old : NumberedFoldedReplayOwners)
    (n : ℕ) (registry : WordOwnerRegistry Kind a w cols) (out : TerminalFoldedCoefficientRecord) :
    (terminalFoldedCoefficientRecordProgram kindBits column).run (old,n,registry) = some out ↔
      out.1 = old.1.1.1.1.map (terminalFoldedRecipe old.1.2.2 n registry) ∧
      out.2.1 = old.1.1.1.2 ∧ terminalFoldedCoefficientKeysProgram.run old = some out.2.2 ∧
      ValidTerminalFoldedReferences out.1 old.1.1.1.1 out.2.2 := by
  rw [terminalFoldedCoefficientRecordProgram_run,terminalFoldedRecipeDirectoryProgram_run]
  constructor
  · intro done
    obtain ⟨roots,keys,emit⟩ := Option.bind_eq_some_iff.mp done
    split at emit
    · rename_i accepted
      obtain rfl := Option.some.inj emit
      exact ⟨rfl,rfl,keys,(terminalFoldedCheckReferencesProgram_run _ _ _).mp accepted⟩
    · cases emit
  · rcases out with ⟨rows,source,roots⟩
    rintro ⟨rfl,rfl,read,valid⟩
    rw [read,Option.bind_some,ite_eq_left ((terminalFoldedCheckReferencesProgram_run _ _ _).mpr valid)]

end SymPlGH.Record
