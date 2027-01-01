module

public import SymPlGH.Problem.CaiChen.CaiChenRecordDescentEntryHeight

/-!
# Progress and frame size of one record iteration

Each active step stores exactly one higher class family. The next
frame is bounded by the row counts of those classes and the
original number of coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement

/-- Projecting a union can retain at most the polynomial row budget
of the expanded class states. -/
theorem entryMarginalDescendWitnessProgram_length_le
    {d : ℕ} (field : SymPlGH.Statement.Presentation d) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (entries : List (SplitLocalClassEntry field))
    (classCount : entries.length ≤ d)
    (classRows : ∀ item ∈ entries,
      item.2.2.2.length ≤ markers.length * d + markers.length * d * d) :
    ((entryMarginalDescendWitnessProgram field fallback operation).run (markers, entries)).2.length ≤
      expandedAmbientFrameRowBudget d markers.length := by
  let occupied := (taggedNonemptyPacketsProgram field).run entries
  let survivors := (survivingClassStatesProgram field).run occupied
  have countOccupied : occupied.length ≤ d := by
    dsimp only [occupied]
    rw [taggedNonemptyPacketsProgram_run, List.length_map]
    exact (List.length_filter_le _ _).trans classCount
  have countSurvivors : survivors.length ≤ d := by
    dsimp only [survivors]
    rw [survivingClassStatesProgram_run, List.length_map]
    exact (List.length_filter_le _ _).trans countOccupied
  have rows : ∀ state ∈ survivors, state.2.length ≤ markers.length * d + markers.length * d * d := by
    intro state present
    obtain ⟨packet, belongs, stateEq, _⟩ :=
      (mem_survivingClassStatesProgram_iff field occupied state).mp present
    dsimp only [occupied] at belongs
    rw [taggedNonemptyPacketsProgram_run] at belongs
    obtain ⟨item, tagged, packetEq⟩ := List.mem_map.mp belongs
    simpa only [← stateEq, ← packetEq] using classRows item (List.mem_of_mem_filter tagged)
  simp only [entryMarginalDescendWitnessProgram_run, entryMarginalRowFrameProgram, Program.parallel_run,
    malTsevDropLastFrameProgram_run, List.length_map, unionExpandedFrameProgram_run]
  exact unionExpandedFrameRows_length_le_priorShape d fallback operation markers.length markers
    survivors rfl countSurvivors rows

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)
variable (arity : Context → ℕ)
variable (malTsev : IsMalTsev operation)
variable (structureData : RecordMarginalStructure F contextBits operation entry arity)
variable (defaultContext : Context)

local notation "P" => F.toMatrixValuePresentation d
local notation "Stage" => RecordDescentState F contextBits fallback operation entry arity
local notation "advance" => recordDescentAdvanceProgram F contextBits fallback operation entry arity
  malTsev structureData defaultContext
local notation "newClasses" => recordDescendClassEntriesProgram F contextBits fallback operation entry arity
  malTsev structureData defaultContext

/-- The descent advance program, on a state with pending entries, appends the new classes and the
    descend witness, and otherwise leaves the state unchanged. -/
theorem recordDescentAdvanceProgram_run_val (state : RecordDescentState F contextBits fallback operation entry arity) :
    ((advance).run state).val =
      if 0 < state.val.2.1.length then
        let classes := (newClasses).run state
        ((state.val.1.1, state.val.1.2 ++ [classes]),
          (entryMarginalDescendWitnessProgram P fallback operation).run (state.val.2.1, classes))
      else state.val :=
  recordDescentAdvanceRawProgram_run F contextBits fallback operation entry arity
    malTsev structureData defaultContext state

/-- The descent advance keeps the base. -/
theorem recordDescentAdvanceProgram_base (state : RecordDescentState F contextBits fallback operation entry arity) :
    ((advance).run state).val.1.1 = state.val.1.1 := by
  rw [recordDescentAdvanceProgram_run_val]
  split <;> rfl

/-- The physical markers bound how many more suffix families can be
stored. Once there are enough, an extra iteration preserves them. -/
theorem recordDescentAdvanceProgram_classCount
    (state : RecordDescentState F contextBits fallback operation entry arity) :
    (((advance).run state).val.1.2).length =
      min (state.val.1.2.length + 1) (state.val.1.1.2.length - 1) := by
  rw [recordDescentAdvanceProgram_run_val]
  have horizon := state.property.history.1
  have active := state.property.markerCount
  unfold recordHistoryPrefixArity at active
  by_cases hs : 0 < state.val.2.1.length
  · simp only [ite_eq_left hs, List.length_append, List.length_singleton]
    exact (min_eq_left (by omega)).symm
  · rw [ite_eq_right hs]
    omega

/-- After advancing an active descent state whose base prefix has length at most `size`, the frame
    has size at most the physical class state budget for `size` and the ambient frame row budget. -/
theorem recordDescentAdvanceProgram_frame_bitBound
    (state : RecordDescentState F contextBits fallback operation entry arity)
    (active : 0 < state.val.2.1.length) (size : ℕ) (bound : state.val.1.1.2.length ≤ size) :
    (physicalTypeSearchSourceEncoding d).size ((advance).run state).val.2 ≤
      physicalClassStateBitBudget d size (expandedAmbientFrameRowBudget d size) := by
  let after := (advance).run state
  have full := recordDescentAdvanceProgram_base F contextBits fallback operation entry arity
    malTsev structureData defaultContext state
  have horizon : state.val.2.1.length ≤ size := by
    have count := state.property.markerCount
    unfold recordHistoryPrefixArity at count
    omega
  have newHorizon : after.val.2.1.length ≤ size := by
    have count := after.property.markerCount
    unfold recordHistoryPrefixArity at count
    have equal := congrArg (fun base : Context × List Unit => base.2.length) full
    change after.val.1.1.2.length = state.val.1.1.2.length at equal
    omega
  obtain ⟨familyCount, familyRows⟩ := recordDescendClassEntriesProgram_shape F contextBits fallback
    operation entry arity malTsev structureData defaultContext state
  have newCount : after.val.2.2.length ≤ expandedAmbientFrameRowBudget d state.val.2.1.length := by
    change (((advance).run state).val.2.2).length ≤ _
    rw [recordDescentAdvanceProgram_run_val, ite_eq_left active]
    exact entryMarginalDescendWitnessProgram_length_le P fallback operation state.val.2.1
      ((newClasses).run state) familyCount.le familyRows
  have mono : expandedAmbientFrameRowBudget d state.val.2.1.length ≤ expandedAmbientFrameRowBudget d size := by
    unfold expandedAmbientFrameRowBudget
    dsimp only
    gcongr
  have typed : ∀ row ∈ after.val.2.2, row.length = after.val.2.1.length := fun row member =>
    (after.property.rowLengths row member).trans after.property.markerCount.symm
  have frame := physicalClassState_size_le d after.val.2.1.length
    (expandedAmbientFrameRowBudget d size) after.val.2 rfl (newCount.trans mono) typed
  refine frame.trans ?_
  unfold physicalClassStateBitBudget
  gcongr

end SymPlGH.Problem.CaiChen
