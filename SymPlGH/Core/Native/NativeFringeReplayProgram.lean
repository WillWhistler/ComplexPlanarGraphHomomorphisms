module

public import SymPlGH.Core.Native.NativeFringeReplayOrder
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Encoding.ListSizeMonotone
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# Print the native fringe replay tape

The writer scans original shore/address entries. It emits only
addresses of the two adjacent fringes for each interchange.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable section

abbrev NativeFringeReplayProgram.namesBits := listBitEncoding natBitEncoding
open NativeFringeReplayProgram
abbrev groupsBits := prodBitEncoding namesBits namesBits
abbrev moveBits := prodBitEncoding natBitEncoding natBitEncoding
abbrev NativeFringeReplayProgram.tapeBits := listBitEncoding moveBits

/-- The bit encoding of fringe sites: a shore bit and a number. -/
abbrev fringeSiteBits := prodBitEncoding boolBitEncoding natBitEncoding
/-- The bit encoding of fringe sort states. -/
abbrev fringeSortStateBits : BitEncoding FringeSortState := prodBitEncoding groupsBits tapeBits

def addFringeProgram :
    Program (FringeSortState × (Bool × ℕ)) FringeSortState
      (stepInputEncoding fringeSortStateBits fringeSiteBits) fringeSortStateBits := by
  let input := stepInputEncoding fringeSortStateBits fringeSiteBits
  let state := projectFirst fringeSortStateBits fringeSiteBits
  let groups := (projectFirst groupsBits tapeBits).comp state
  let history := (projectSecond groupsBits tapeBits).comp state
  let left := (projectFirst namesBits namesBits).comp groups
  let right := (projectSecond namesBits namesBits).comp groups
  let entry := projectSecond fringeSortStateBits fringeSiteBits
  let shore := (projectFirst boolBitEncoding natBitEncoding).comp entry
  let name := (projectSecond boolBitEncoding natBitEncoding).comp entry
  let site := (singletonFramedList natBitEncoding).comp name
  let join := appendFramedList natBitEncoding
  let leftAdded := (join.comp (left.fanout site)).fanout right
  let rightAdded := left.fanout (join.comp (right.fanout site))
  let grouped := (selectByBool groupsBits).comp (shore.fanout (rightAdded.fanout leftAdded))
  let undoOrder := (reverseFramedList natBitEncoding).comp left
  let interchanges := (retainedWordRow (swapProduct natBitEncoding natBitEncoding)).comp (name.fanout undoOrder)
  let active := (selectByBool tapeBits).comp (shore.fanout (interchanges.fanout (constant input tapeBits [])))
  exact grouped.fanout ((appendFramedList moveBits).comp (history.fanout active))

@[simp] theorem addFringeProgram_run (state : FringeSortState) (site : Bool × ℕ) :
    addFringeProgram.run (state,site) = state.add site := by
  rcases site with ⟨shore,name⟩
  cases shore <;> simp [addFringeProgram,FringeSortState.add,FringeSortState.moves,retainedWordRow_run]

private def BoundedFringeNames (size : ℕ) (state : FringeSortState) : Prop :=
  (∀ name ∈ state.1.1, natBitEncoding.size name ≤ size) ∧
  (∀ name ∈ state.1.2, natBitEncoding.size name ≤ size) ∧
  ∀ move ∈ state.2, moveBits.size move ≤ 3*size + 1

private theorem boundedFringeNames_add {size : ℕ} (state : FringeSortState) (site : Bool × ℕ)
    (old : BoundedFringeNames size state) (fit : natBitEncoding.size site.2 ≤ size) :
    BoundedFringeNames size (state.add site) := by
  obtain ⟨shore,address⟩ := site
  have withSite (names : List ℕ) (allFit : ∀ name ∈ names, natBitEncoding.size name ≤ size) :
      ∀ name ∈ names ++ [address], natBitEncoding.size name ≤ size := by
    intro name live
    rcases List.mem_append.mp live with mem | same
    · exact allFit name mem
    · exact List.mem_singleton.mp same ▸ fit
  cases shore
  · simpa [FringeSortState.add,FringeSortState.moves,BoundedFringeNames] using
      And.intro (withSite state.1.1 old.1) (And.intro old.2.1 old.2.2)
  · refine ⟨old.1,withSite state.1.2 old.2.1,?_⟩
    intro move live
    change move ∈ state.2 ++ (state.1.1.reverse.map fun name => (name,address)) at live
    rcases List.mem_append.mp live with before | added
    · exact old.2.2 move before
    obtain ⟨name,mem,rfl⟩ := List.mem_map.mp added
    have first := old.1 name (List.mem_reverse.mp mem)
    rw [moveBits,prodBitEncoding_size]
    change 2*natBitEncoding.size name + 1 + natBitEncoding.size address ≤ 3*size+1
    change natBitEncoding.size address ≤ size at fit
    omega

private theorem boundedFringeNames_fold {size : ℕ} (state : FringeSortState) (word : FringeWord)
    (old : BoundedFringeNames size state) (fit : ∀ site ∈ word, natBitEncoding.size site.2 ≤ size) :
    BoundedFringeNames size (word.foldl FringeSortState.add state) := by
  induction word generalizing state with
  | nil => exact old
  | cons site tail ih =>
    exact ih (state.add site) (boundedFringeNames_add state site old (fit site List.mem_cons_self))
      (fun next earlier => fit next (List.mem_cons_of_mem site earlier))

theorem fringeSort_prefix_size :
    IntermediateStateSizeBound fringeSortStateBits fringeSiteBits addFringeProgram.run (monomialMajorant 128 3) := by
  intro initial sites used remaining split
  let size := (inputEncoding fringeSortStateBits fringeSiteBits).size (initial,sites)
  have inputSize : size =
      2*fringeSortStateBits.size initial + 1 + (listBitEncoding fringeSiteBits).size sites :=
    prodBitEncoding_size _ _ _
  have sitesFit : (listBitEncoding fringeSiteBits).size sites ≤ size := by omega
  have initialFit : fringeSortStateBits.size initial ≤ size := by omega
  simp only [fringeSortStateBits,groupsBits,prodBitEncoding_size] at initialFit
  have leftFit : namesBits.size initial.1.1 ≤ size := by omega
  have rightFit : namesBits.size initial.1.2 ≤ size := by omega
  have tapeFit : tapeBits.size initial.2 ≤ size := by omega
  have siteCount := (length_le_listBitEncodingSize fringeSiteBits sites).trans sitesFit
  have usedCount : used.length ≤ size := by
    rw [split,List.length_append] at siteCount
    omega
  have wordFit (site : Bool × ℕ) (mem : site ∈ used) : natBitEncoding.size site.2 ≤ size := by
    have all : site ∈ sites := by rw [split]; exact List.mem_append_left _ mem
    have sizeCell := (bitEncoding_size_le_listBitEncoding_size_of_mem fringeSiteBits sites site all).trans sitesFit
    rw [fringeSiteBits,prodBitEncoding_size] at sizeCell
    omega
  have firstFits : BoundedFringeNames size initial := by
    refine ⟨fun name mem => ?_,fun name mem => ?_,fun move mem => ?_⟩
    · exact (bitEncoding_size_le_listBitEncoding_size_of_mem natBitEncoding initial.1.1 name mem).trans leftFit
    · exact (bitEncoding_size_le_listBitEncoding_size_of_mem natBitEncoding initial.1.2 name mem).trans rightFit
    · have cell := (bitEncoding_size_le_listBitEncoding_size_of_mem moveBits initial.2 move mem).trans tapeFit
      omega
  let final := used.foldl FringeSortState.add initial
  have fits := boundedFringeNames_fold initial used firstFits wordFit
  have leftCount := (length_le_listBitEncodingSize natBitEncoding initial.1.1).trans leftFit
  have rightCount := (length_le_listBitEncodingSize natBitEncoding initial.1.2).trans rightFit
  have tapeCount := (length_le_listBitEncodingSize moveBits initial.2).trans tapeFit
  have partition := fold_add_partition used initial
  change final.1.1 = _ ∧ final.1.2 = _ at partition
  have leftLen : final.1.1.length ≤ 2*size := by
    rw [partition.1,List.length_append,List.length_map]
    have shorter := List.length_filter_le (fun site : Bool × ℕ => !site.1) used
    omega
  have rightLen : final.1.2.length ≤ 2*size := by
    rw [partition.2,List.length_append,List.length_map]
    have shorter := List.length_filter_le (Prod.fst : Bool × ℕ → Bool) used
    omega
  have moves := fold_add_moves_le used initial (2*size) (by omega)
  have traceLen : final.2.length ≤ size + 2*size^2 := by
    have stepBound := Nat.mul_le_mul_right (2*size) usedCount
    change final.2.length ≤ initial.2.length + used.length*(2*size) at moves
    nlinarith
  have leftBits : namesBits.size final.1.1 ≤ 2*((2*size)*(size+1)+1) :=
    (listBitEncoding_size_le natBitEncoding final.1.1 size fits.1).trans (by gcongr)
  have rightBits : namesBits.size final.1.2 ≤ 2*((2*size)*(size+1)+1) :=
    (listBitEncoding_size_le natBitEncoding final.1.2 size fits.2.1).trans (by gcongr)
  have traceBits : tapeBits.size final.2 ≤ 2*((size + 2*size^2)*(3*size+2)+1) := by
    have encoded := listBitEncoding_size_le moveBits final.2 (3*size+1) fits.2.2
    exact encoded.trans (by gcongr)
  simp only [stateAfter,addFringeProgram_run,monomialMajorant_eval]
  change fringeSortStateBits.size final ≤ 128*(size+1)^3
  rw [fringeSortStateBits,groupsBits,prodBitEncoding_size,prodBitEncoding_size]
  nlinarith

/-- The paid writer prints the stable two-shore partition and the
ordered interchange tape on the original names. -/
def sortFringesProgram : Program FringeWord FringeSortState (listBitEncoding fringeSiteBits) fringeSortStateBits :=
  let input := listBitEncoding fringeSiteBits
  (threadedListFold fringeSortStateBits fringeSiteBits addFringeProgram 128 3 fringeSort_prefix_size).comp
    ((constant input fringeSortStateBits (([],[]),[])).fanout (Program.identity input))

/-- The fringe sort program sorts the fringes. -/
@[simp] theorem sortFringesProgram_run (sites : FringeWord) : sortFringesProgram.run sites = sortFringes sites := by
  simp [sortFringesProgram,sortFringes,foldWords]

end
end SymPlGH.NativeOwner
