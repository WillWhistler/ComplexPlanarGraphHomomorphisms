module

public import SymPlGH.Problem.Projected.ProjectedLiveHostArchive
public import SymPlGH.Problem.Projected.ProjectedHostCornerReopening
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Find the current projected host of an original flag

Resolve the saved rows and the current hosts in one archive read.
Search only the suffix that corresponds to the live physical roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_projectedLiveHostSelect := natBitEncoding
abbrev B_projectedLiveHostSelect := boolBitEncoding
abbrev ProjectedLiveHostSelect.Mark := liveHostProjectorMarkBits
open ProjectedLiveHostSelect
abbrev ProjectedLiveHostSelect.Marks := optionBitEncoding Mark
abbrev ProjectedLiveHostSelect.Token := projectedHostTokenBits
abbrev ProjectedLiveHostSelect.Tape := listBitEncoding Token
abbrev ProjectedLiveHostSelect.Tapes := listBitEncoding Tape
abbrev Row_projectedLiveHostSelect := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_projectedLiveHostSelect := listBitEncoding Row_projectedLiveHostSelect
abbrev ProjectedLiveHostSelect.Banks := prodBitEncoding Rows_projectedLiveHostSelect Rows_projectedLiveHostSelect
abbrev Input_projectedLiveHostSelect := prodBitEncoding Banks Mark
abbrev ProjectedLiveHostSelect.Choices := listBitEncoding unitBitEncoding
abbrev ProjectedLiveHostSelect.Leaf := optionBitEncoding projectedHostLeafBits
abbrev ProjectedLiveHostSelect.Op := sumBitEncoding (prodBitEncoding N_projectedLiveHostSelect Choices) (prodBitEncoding unitBitEncoding Choices)

def projectedHostTokenMarkProgram : Program ProjectedHostToken (Option LiveHostProjectorMark) Token Marks := by
  let read := twoWaySumProgram (constant archivedHostFringeBits Marks none) (optionSome Mark)
  let tag := projectFirst Leaf Choices
  let known := read.comp ((optionGetD projectedHostLeafBits (.inr (false,0))).comp tag)
  let readLeaf := (selectByBool Marks).comp (((optionIsSome projectedHostLeafBits).comp tag).fanout
    (known.fanout (constant (prodBitEncoding Leaf Choices) Marks none)))
  exact twoWaySumProgram readLeaf (constant Op Marks none)

private theorem projectedHostTokenMarkProgram_run (token : ProjectedHostToken) :
    projectedHostTokenMarkProgram.run token = projectedHostTokenMark token := by
  rcases token with ⟨_ | tag,choices⟩ | op
  · rfl
  · cases tag <;> rfl
  · rfl

def projectedHostContainsMarkProgram :
    Program (LiveHostProjectorMark × List ProjectedHostToken) Bool (prodBitEncoding Mark Tape) B_projectedLiveHostSelect :=
  let target := (optionSome Mark).comp (projectFirst Mark Tape)
  let tags := (mapFramedList projectedHostTokenMarkProgram).comp (projectSecond Mark Tape)
  let index := (firstIndexFramedList Marks).comp (target.fanout tags)
  let size := (lengthFramedList Marks).comp tags
  lessThan.comp (index.fanout size)

private theorem projectedHostContainsMarkProgram_run (mark : LiveHostProjectorMark) (tape : List ProjectedHostToken) :
    projectedHostContainsMarkProgram.run (mark,tape) = decide (mark ∈ tape.filterMap projectedHostTokenMark) := by
  simp only [projectedHostContainsMarkProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    mapFramedList_run,optionSome_run,firstIndexFramedList_run,lengthFramedList_run,lessThan_run,
    List.idxOf_lt_length_iff]
  have presence : some mark ∈ tape.map projectedHostTokenMark ↔ mark ∈ tape.filterMap projectedHostTokenMark := by
    rw [List.mem_map,List.mem_filterMap]
  rw [show projectedHostTokenMarkProgram.run = projectedHostTokenMark from funext projectedHostTokenMarkProgram_run]
  by_cases used : mark ∈ tape.filterMap projectedHostTokenMark
  · simp only [decide_eq_true used,decide_eq_true (presence.mpr used)]
  · simp [used,presence]

/-- Resolve each live host in its own numbered roster position. -/
def projectedLiveHostTapesProgram :
    Program (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction))
      (List (List ProjectedHostToken)) Banks Tapes :=
  let all := projectedHostPostordersProgram.comp (appendFramedList Row_projectedLiveHostSelect)
  let size := (lengthFramedList Row_projectedLiveHostSelect).comp (projectFirst Rows_projectedLiveHostSelect Rows_projectedLiveHostSelect)
  (dropVariableFramedList Tape).comp (size.fanout all)

/-- Running `projectedLiveHostTapesProgram` on `(saved,live)` returns
    `(projectedHostPostordersProgram.run (saved ++ live)).drop saved.length`. -/
theorem projectedLiveHostTapesProgram_run (saved live : List (List ProjectedHostLocalInstruction)) :
    projectedLiveHostTapesProgram.run (saved,live) =
      (projectedHostPostordersProgram.run (saved ++ live)).drop saved.length := by
  simp only [projectedLiveHostTapesProgram,Program.comp_run,Program.fanout_run,
    appendFramedList_run,projectFirst_run,lengthFramedList_run,dropVariableFramedList_run]

/-- The live host tapes program reads the postorders of the saved and live trees from the archive. -/
theorem projectedLiveHostTapesProgram_read
    {saved live : List (List ProjectedHostLocalInstruction)} {trees : ℕ → ProjectedHostTree}
    (archive : ProjectedHostArchiveRead (saved ++ live) trees)
    (linear : (AddressedPostorder.references (saved ++ live)).Nodup) :
    projectedLiveHostTapesProgram.run (saved,live) =
      List.ofFn (fun i : Fin live.length => (trees (saved.length+i.val)).postorder) := by
  let tapes := projectedHostPostordersProgram.run (saved ++ live)
  have length : tapes.length = saved.length+live.length := by
    dsimp only [tapes,projectedHostPostordersProgram]
    rw [AddressedPostorder.postordersProgram_exact_of_linearReferences _ _ linear archive.1,
      AddressedPostorder.postorders_length,List.length_append]
  rw [projectedLiveHostTapesProgram_run]
  change tapes.drop saved.length = _
  apply List.ext_getElem
  · rw [List.length_drop,length,List.length_ofFn,Nat.add_sub_cancel_left]
  · intro i inDrop inList
    have within : i < live.length := by simpa only [List.length_ofFn] using inList
    have found : tapes[saved.length+i]? = some (trees (saved.length+i)).postorder :=
      projectedHostPostordersProgram_reads archive linear (saved.length+i)
        (by rw [List.length_append]; omega)
    have fits : saved.length+i < tapes.length := by rw [length]; omega
    rw [List.getElem?_eq_getElem fits] at found
    rw [List.getElem_drop,List.getElem_ofFn]
    exact Option.some.inj found

/-- Return the physical host row containing the named projector.
The end index signals an absent flag. -/
def projectedLiveHostIndexProgram :
    Program ((List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
        LiveHostProjectorMark)
      ℕ Input_projectedLiveHostSelect N_projectedLiveHostSelect :=
  let archive := projectFirst Banks Mark
  let key := projectSecond Banks Mark
  let tapes := projectedLiveHostTapesProgram.comp archive
  let hits := (retainedWordRow projectedHostContainsMarkProgram).comp (key.fanout tapes)
  (firstIndexFramedList B_projectedLiveHostSelect).comp ((constant Input_projectedLiveHostSelect B_projectedLiveHostSelect true).fanout hits)

/-- The live host index is the index of the first tape containing the mark. -/
theorem projectedLiveHostIndexProgram_run (saved live : List (List ProjectedHostLocalInstruction))
    (mark : LiveHostProjectorMark) :
    projectedLiveHostIndexProgram.run ((saved,live),mark) =
      ((projectedLiveHostTapesProgram.run (saved,live)).map
        (fun tape => decide (mark ∈ tape.filterMap projectedHostTokenMark))).idxOf true := by
  simp only [projectedLiveHostIndexProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,retainedWordRow_run,projectedHostContainsMarkProgram_run,constant_run,firstIndexFramedList_run]

/-- A present original flag determines a row at a valid physical
index. In a roster with one host for that flag, this is its exact
recorded row. -/
theorem projectedLiveHostIndexProgram_exact
    {saved live : List (List ProjectedHostLocalInstruction)} {trees : ℕ → ProjectedHostTree}
    (archive : ProjectedHostArchiveRead (saved ++ live) trees)
    (linear : (AddressedPostorder.references (saved ++ live)).Nodup)
    (mark : LiveHostProjectorMark)
    (present : ∃ i : Fin live.length, mark ∈ (projectedHostCornerOccurrences (trees (saved.length+i.val))).map
        Prod.fst) :
    let i := projectedLiveHostIndexProgram.run ((saved,live),mark)
    i < live.length ∧ mark ∈ (projectedHostCornerOccurrences (trees (saved.length+i))).map Prod.fst := by
  rw [projectedLiveHostIndexProgram_run,projectedLiveHostTapesProgram_read archive linear]
  simp only [List.map_ofFn]
  let found : Fin live.length → Bool :=
    fun i => decide (mark ∈ (trees (saved.length+i.val)).postorder.filterMap projectedHostTokenMark)
  change (List.ofFn found).idxOf true < live.length ∧ _
  obtain ⟨i,seen⟩ := present
  have someTrue : true ∈ List.ofFn found := by
    rw [List.mem_ofFn]
    exact ⟨i,decide_eq_true (projectedHostCornerOccurrences_marks _ ▸ seen)⟩
  have valid : (List.ofFn found).idxOf true < live.length := by
    simpa only [List.length_ofFn] using List.idxOf_lt_length_iff.mpr someTrue
  refine ⟨valid,?_⟩
  have hit := List.getElem?_idxOf someTrue
  rw [List.getElem?_ofFn,dite_eq_left valid] at hit
  exact (projectedHostCornerOccurrences_marks _).symm ▸ of_decide_eq_true (Option.some.inj hit)

end SymPlGH.Record
