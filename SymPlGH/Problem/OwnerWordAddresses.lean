module

public import SymPlGH.Problem.RawOwnerDependencies
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# Keep word addresses and saved owner addresses aligned

A word replay appends its own rows. The owner tape can also contain
local coefficient rows. Its address table gives each new word its
own fresh owner row and preserves the older owner references.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2500

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Bundle" => Fin cols → OwnerCornerInstruction Kind a w cols
local notation "BundleBits" => finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols)
local notation "RowBits" => ownerCornerInstructionBits kindBits a w cols
local notation "Rows" => listBitEncoding BundleBits
abbrev N_ownerWordAddresses := natBitEncoding
abbrev OwnerWordAddresses.Names := listBitEncoding N_ownerWordAddresses
open OwnerWordAddresses
local notation "Columns" => ownerColumnBits cols
local notation "Child" => optionBitEncoding Columns

/-- The registry of word addresses together with the saved owner instruction rows. -/
abbrev WordOwnerRegistry (Kind : Type) (a w cols : ℕ) :=
  List ℕ × List (Fin cols → OwnerCornerInstruction Kind a w cols)

/-- The bit encoding of `WordOwnerRegistry Kind a w cols`, as pairs of `Names` and `Rows`. -/
abbrev wordOwnerRegistryBits : BitEncoding (WordOwnerRegistry Kind a w cols) := prodBitEncoding Names Rows

/-- Keep the printed constructor and physical occurrence slots.
Each child reads through the stable word address table. -/
def bindWordOwnerAddresses (addresses : List ℕ) (row : OwnerCornerInstruction Kind a w cols) :
    OwnerCornerInstruction Kind a w cols :=
  (row.1,fun port => (row.2 port).bind (fun child => addresses[child.1]?.map (fun i => (i,child.2))))

def bindWordOwnerChildProgram (fallback : Fin cols) :
    Program (List ℕ × Option (OwnerColumn cols)) (Option (OwnerColumn cols))
      (prodBitEncoding Names Child) Child := by
  let read : Program (OwnerColumn cols × List ℕ) (Option (OwnerColumn cols))
      (prodBitEncoding Columns Names) Child := by
    let child := projectFirst Columns Names
    let address := (projectFirst N_ownerWordAddresses (finBitEncoding cols)).comp child
    let column := (projectSecond N_ownerWordAddresses (finBitEncoding cols)).comp child
    let old := projectSecond Columns Names
    let new := (selectOptionalFramedList N_ownerWordAddresses).comp (address.fanout old)
    exact (mapOptionWithRetained (projectSecond N_ownerWordAddresses (finBitEncoding cols)) 0).comp (new.fanout column)
  exact (bindOptionWithRetained read (0,fallback)).comp (swapProduct Names Child)

private theorem bindWordOwnerChildProgram_run (fallback : Fin cols) (addresses : List ℕ)
    (child : Option (OwnerColumn cols)) :
    (bindWordOwnerChildProgram fallback).run (addresses,child) =
      child.bind (fun c => addresses[c.1]?.map (fun i => (i,c.2))) := by
  simp only [bindWordOwnerChildProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    swapProduct_run,bindOptionWithRetained_run,mapOptionWithRetained_run,selectOptionalFramedList_run]

def bindWordOwnerRowProgram (col : Fin cols) : Program (List ℕ × OwnerCornerInstruction Kind a w cols)
    (OwnerCornerInstruction Kind a w cols) (prodBitEncoding Names RowBits) RowBits := by
  let head := prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits))
  let tail := finitePiBitEncoding (fun _ : Fin w => Child)
  let input := prodBitEncoding Names RowBits
  let row := projectSecond Names RowBits
  let saved := (projectSecond head tail).comp row
  let read (p : Fin w) := (bindWordOwnerChildProgram col).comp ((projectFirst Names RowBits).fanout
    ((finitePiGet (fun _ : Fin w => Child) p).comp saved))
  exact ((projectFirst head tail).comp row).fanout (tableFixedPrograms input Child read)

private theorem bindWordOwnerRowProgram_run (col : Fin cols) (addresses : List ℕ)
    (row : OwnerCornerInstruction Kind a w cols) :
    (bindWordOwnerRowProgram kindBits col).run (addresses,row) = bindWordOwnerAddresses addresses row := by
  apply Prod.ext
  · rfl
  · funext p
    simp only [bindWordOwnerRowProgram,bindWordOwnerAddresses,Program.comp_run,Program.fanout_run,projectFirst_run,
      projectSecond_run,tableFixedPrograms_run,finitePiGet_run,bindWordOwnerChildProgram_run]

def bindWordOwnerBundleProgram : Program (List ℕ × Bundle) Bundle
    (prodBitEncoding Names BundleBits) BundleBits := by
  let args := prodBitEncoding Names BundleBits
  let rows := projectSecond Names BundleBits
  let data (col : Fin cols) := (projectFirst Names BundleBits).fanout
    ((finitePiGet (fun _ : Fin cols => RowBits) col).comp rows)
  exact tableFixedPrograms args RowBits fun col => (bindWordOwnerRowProgram kindBits col).comp (data col)

private theorem bindWordOwnerBundleProgram_run (addresses : List ℕ) (bundle : Bundle) :
    (bindWordOwnerBundleProgram kindBits).run (addresses, bundle) =
        fun col => bindWordOwnerAddresses addresses (bundle col) := by
  funext col
  simp only [bindWordOwnerBundleProgram,tableFixedPrograms_run,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,finitePiGet_run,bindWordOwnerRowProgram_run]

local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits

/-- Issue one fresh owner handle per appended word. The previous
tape can already contain detached coefficient instructions. -/
def appendWordOwnerRowsProgram : Program (WordOwnerRegistry Kind a w cols × List Bundle)
    (WordOwnerRegistry Kind a w cols) (prodBitEncoding Registry Rows) Registry := by
  let prior := projectFirst Registry Rows
  let extra := projectSecond Registry Rows
  let old := (projectSecond Names Rows).comp prior
  let begin := (lengthFramedList BundleBits).comp old
  let assigned := ((mapFramedList (projectFirst N_ownerWordAddresses BundleBits)).comp (enumerateFramedList BundleBits)).comp extra
  let addresses := (retainedWordRow add).comp (begin.fanout assigned)
  let full := (appendFramedList N_ownerWordAddresses).comp (((projectFirst Names Rows).comp prior).fanout addresses)
  let newRows := (retainedWordRow (bindWordOwnerBundleProgram kindBits)).comp (full.fanout extra)
  exact full.fanout ((appendFramedList BundleBits).comp (old.fanout newRows))

/-- The append program adds the owner rows and keeps the word addresses. -/
theorem appendWordOwnerRowsProgram_run (prior : WordOwnerRegistry Kind a w cols) (rows : List Bundle) :
    let addresses := prior.1 ++ rows.mapIdx (fun i _ => prior.2.length+i)
    (appendWordOwnerRowsProgram kindBits).run (prior,rows) =
      (addresses,prior.2 ++ rows.map (fun row col => bindWordOwnerAddresses addresses (row col))) := by
  simp only [appendWordOwnerRowsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    lengthFramedList_run,enumerateFramedList_run,mapFramedList_run,appendFramedList_run,retainedWordRow_run,
    bindWordOwnerBundleProgram_run,add_run,List.mapIdx_eq_ofFn,List.map_ofFn,Function.comp_def]

/-- Both tapes retain their earlier indices. Every new word number
selects the corresponding installed row on the real owner tape. -/
theorem appendWordOwnerRowsProgram_addresses (prior : WordOwnerRegistry Kind a w cols) (rows : List Bundle)
    (i : ℕ) (row : Bundle) (printed : rows[i]? = some row) :
    let written := (appendWordOwnerRowsProgram kindBits).run (prior,rows)
    prior.1 <+: written.1 ∧ prior.2 <+: written.2 ∧
      written.1[prior.1.length+i]? = some (prior.2.length+i) ∧
      written.2[prior.2.length+i]? = some (fun col => bindWordOwnerAddresses written.1 (row col)) := by
  rw [appendWordOwnerRowsProgram_run]
  refine ⟨List.prefix_append _ _,List.prefix_append _ _,?_,?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_mapIdx,printed,
      Option.map_some]
  · rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_map,printed,
      Option.map_some]


/-- Every old word reference and every within-suffix reference
still points to an earlier real owner slot after the append. -/
theorem appendWordOwnerRowsProgram_earlier
    (prior : WordOwnerRegistry Kind a w cols) (rows : List Bundle)
    (oldReads : RawOwnerTapeEarlier prior.2)
    (used : ∀ h ∈ prior.1, h < prior.2.length)
    (localReads : ∀ (i : ℕ) (row : Bundle), rows[i]? = some row →
      ∀ (c : Fin cols) (port : Fin w) (child : OwnerColumn cols),
        (row c).2 port = some child → child.1 < prior.1.length+i) :
    RawOwnerTapeEarlier ((appendWordOwnerRowsProgram kindBits).run (prior,rows)).2 := by
  rw [appendWordOwnerRowsProgram_run]
  let addresses := prior.1 ++ rows.mapIdx (fun i _ => prior.2.length+i)
  intro i actual atCell col port child atChild
  by_cases earlier : i < prior.2.length
  · rw [List.getElem?_append_left earlier] at atCell
    exact oldReads i actual atCell col port child atChild
  · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier),List.getElem?_map] at atCell
    obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp atCell
    change ((row col).2 port).bind (fun w => addresses[w.1]?.map (fun j => (j,w.2))) = some child at atChild
    obtain ⟨word,usedChild,found⟩ := Option.bind_eq_some_iff.mp atChild
    obtain ⟨j,gets,rfl⟩ := Option.map_eq_some_iff.mp found
    have earlyWord := localReads (i-prior.2.length) row atRow col port word usedChild
    by_cases saved : word.1 < prior.1.length
    · change (prior.1 ++ rows.mapIdx (fun i _ => prior.2.length+i))[word.1]? = some j at gets
      rw [List.getElem?_append_left saved] at gets
      have old := used j (List.mem_of_getElem? gets)
      exact old.trans_le (Nat.le_of_not_gt earlier)
    · have inside : word.1-prior.1.length < rows.length := by
        have rowWithin := (List.getElem?_eq_some_iff.mp atRow).1
        omega
      change (prior.1 ++ rows.mapIdx (fun i _ => prior.2.length+i))[word.1]? = some j at gets
      rw [List.getElem?_append_right (Nat.le_of_not_gt saved),List.getElem?_mapIdx,
        List.getElem?_eq_getElem inside,Option.map_some,Option.some.injEq] at gets
      change j < i
      omega

end SymPlGH.Record
