module

public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleForests
public import Mathlib.Data.List.Flatten

/-!
# Original edge names are disjoint across the two forests

The tags assign either both edges to one forest or one edge to
each. Each ID belongs to the retired original dart word of that
record. Those words have disjoint physical occurrences.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold

private theorem prefix_records_exact (state : NumericCheckerboardScheduleState)
    (old : ∀ entry ∈ state.2, entry = numericCheckerboardEdit entry.1.1 entry.1.2) (clock : List Unit) :
    ∀ entry ∈ (stateAfter numericCheckerboardScheduleTickProgram.run state clock).2,
      entry = numericCheckerboardEdit entry.1.1 entry.1.2 := by
  induction clock generalizing state with
  | nil => exact old
  | cons tick clock ih =>
    change ∀ entry ∈ (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleTickProgram.run (state,tick)) clock).2, _
    rw [numericCheckerboardScheduleTickProgram_run]
    cases numericCheckerboardMoveSelectorProgram.run state.1.2 with
    | none => exact ih state old
    | some address =>
      apply ih
      intro entry recorded
      rw [numericCheckerboardScheduleAdvance_history,List.mem_append,List.mem_singleton] at recorded
      rcases recorded with earlier | rfl
      · exact old _ earlier
      · rfl

/-- A prefix record is exactly the writer's edit for its kind and
four displayed original addresses. -/
theorem numericCheckerboardSchedulePrefix_records_exact (code : MapCode) (root : Fin code.dartCount)
    (clock : List Unit) :
    ∀ entry ∈ (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val) clock).2,
      entry = numericCheckerboardEdit entry.1.1 entry.1.2 :=
  prefix_records_exact _ (by simp [numericCheckerboardScheduleInitial]) clock

/-- Every schedule record is the edit of its kind and dart. -/
theorem numericCheckerboardScheduleRecords_exact (code : MapCode) (root : Fin code.dartCount) :
    ∀ entry ∈ (numericCheckerboardScheduleProgram.run (code.checkerboardMoveRows,root.val)).2,
      entry = numericCheckerboardEdit entry.1.1 entry.1.2 := by
  rw [numericCheckerboardScheduleProgram_exact _ _ (numericCheckerboardScheduleInputBound_mapCode code root)]
  exact code.numericCheckerboardSchedulePrefix_records_exact root _

private theorem min_mem_pair (a b : ℕ) : min a b ∈ [a,b] := by
  by_cases first : a ≤ b
  · simp [min_eq_left first]
  · simp [min_eq_right (Nat.le_of_not_ge first)]

private theorem record_roles (entry : NumericCheckerboardEdit)
    (shape : ∃ a b c d : ℕ, entry.1.2 = [a,b,c,d])
    (exactEntry : entry = numericCheckerboardEdit entry.1.1 entry.1.2)
    (simple : entry.1.2.Nodup) :
    entry.2.1 ⊆ entry.1.2 ∧ entry.2.2 ⊆ entry.1.2 ∧ (entry.2.1 ++ entry.2.2).Nodup := by
  obtain ⟨a,b,c,d,word⟩ := shape
  let first := min a c
  let second := min b d
  have read : entry.2 = if entry.1.1 = 0 then ([first,second],[])
      else if entry.1.1 = 1 then ([],[first,second]) else ([first],[second]) := by
    have set := congrArg Prod.snd exactEntry
    rw [word] at set
    exact set
  have firstListed : first ∈ entry.1.2 := by
    have member := min_mem_pair a c
    rw [word]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    exact member.elim Or.inl (fun eq => Or.inr (Or.inr (Or.inl eq)))
  have secondListed : second ∈ entry.1.2 := by
    have member := min_mem_pair b d
    rw [word]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    exact member.elim (fun eq => Or.inr (Or.inl eq)) (fun eq => Or.inr (Or.inr (Or.inr eq)))
  have both : [first,second] ⊆ entry.1.2 := by
    intro x member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact firstListed
    · exact secondListed
  have apart : first ≠ second := by
    have order : ([a,c] ++ [b,d]).Perm [a,b,c,d] := List.Perm.cons a (List.Perm.swap b c [d])
    rw [word] at simple
    have disjoint := (List.nodup_append'.mp (order.nodup_iff.mpr simple)).2.2
    intro same
    have right : first ∈ [b,d] := by rw [same]; exact min_mem_pair b d
    exact disjoint (min_mem_pair a c) right
  rw [read]
  by_cases dt : entry.1.1 = 0
  · rw [ite_eq_left dt]
    exact ⟨both,by simp,by simp [apart]⟩
  · rw [ite_eq_right dt]
    by_cases bg : entry.1.1 = 1
    · rw [ite_eq_left bg]
      exact ⟨by simp,both,by simp [apart]⟩
    · rw [ite_eq_right bg]
      exact ⟨by simpa using firstListed,by simpa using secondListed,by simp [apart]⟩

private theorem history_names_nodup (history : List NumericCheckerboardEdit)
    (shape : ∀ entry ∈ history, ∃ a b c d : ℕ, entry.1.2 = [a,b,c,d])
    (exactEntries : ∀ entry ∈ history, entry = numericCheckerboardEdit entry.1.1 entry.1.2)
    (once : (numericCheckerboardRecordedDarts history).Nodup) :
    ((history.flatMap (fun entry => entry.2.1)) ++ (history.flatMap (fun entry => entry.2.2))).Nodup := by
  induction history with
  | nil => simp
  | cons head tail ih =>
    have whole : (head.1.2 ++ numericCheckerboardRecordedDarts tail).Nodup := once
    obtain ⟨simple,restSimple,separate⟩ := List.nodup_append'.mp whole
    have headRoles := record_roles head (shape head List.mem_cons_self) (exactEntries head List.mem_cons_self) simple
    have restRoles := ih (fun entry there => shape entry (List.mem_cons_of_mem _ there))
      (fun entry there => exactEntries entry (List.mem_cons_of_mem _ there)) restSimple
    obtain ⟨firstSimple,secondSimple,headDisjoint⟩ := List.nodup_append'.mp headRoles.2.2
    obtain ⟨restFirst,restSecond,restDisjoint⟩ := List.nodup_append'.mp restRoles
    have inTail (entry : NumericCheckerboardEdit) (there : entry ∈ tail) (x : ℕ)
        (named : x ∈ entry.2.1 ∨ x ∈ entry.2.2) : x ∈ numericCheckerboardRecordedDarts tail := by
      rw [numericCheckerboardRecordedDarts,List.mem_flatMap]
      refine ⟨entry,there,?_⟩
      have subword := (List.singleton_sublist.mpr there).flatMap (fun edit => edit.1.2)
      have simpleEntry : entry.1.2.Nodup := restSimple.sublist (by
        simpa only [numericCheckerboardRecordedDarts,List.flatMap_singleton] using subword)
      have exactRoles := record_roles entry (shape entry (List.mem_cons_of_mem _ there))
        (exactEntries entry (List.mem_cons_of_mem _ there)) simpleEntry
      exact named.elim (fun left => exactRoles.1 left) (fun right => exactRoles.2.1 right)
    have remainingPrimal (x : ℕ) (listed : x ∈ tail.flatMap (fun edit => edit.2.1)) :
        x ∈ numericCheckerboardRecordedDarts tail := by
      obtain ⟨entry,there,named⟩ := List.mem_flatMap.mp listed
      exact inTail entry there x (Or.inl named)
    have remainingDual (x : ℕ) (listed : x ∈ tail.flatMap (fun edit => edit.2.2)) :
        x ∈ numericCheckerboardRecordedDarts tail := by
      obtain ⟨entry,there,named⟩ := List.mem_flatMap.mp listed
      exact inTail entry there x (Or.inr named)
    simp only [List.flatMap_cons]
    apply List.nodup_append'.mpr
    refine ⟨?_,?_,?_⟩
    · exact List.nodup_append'.mpr ⟨firstSimple,restFirst,
        fun _ start finish => separate (headRoles.1 start) (remainingPrimal _ finish)⟩
    · exact List.nodup_append'.mpr ⟨secondSimple,restSecond,
        fun _ start finish => separate (headRoles.2.1 start) (remainingDual _ finish)⟩
    · intro x primal dual
      simp only [List.mem_append] at primal dual
      rcases primal with left | left <;> rcases dual with right | right
      · exact headDisjoint left right
      · exact separate (headRoles.1 left) (remainingDual x right)
      · exact separate (headRoles.2.1 right) (remainingPrimal x left)
      · exact restDisjoint left right

/-- The two roles of a move use only names from that move's own
four retired original addresses. -/
theorem numericCheckerboardSchedulePrefix_recordEdges (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring) (root : Fin code.dartCount)
    (clock : List Unit) :
    let history := (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val) clock).2
    ∀ entry ∈ history, entry.2.1 ⊆ entry.1.2 ∧ entry.2.2 ⊆ entry.1.2 := by
  obtain ⟨_, partition, paired⟩ := code.numericCheckerboardSchedulePrefix_history plane colour root clock
  have records := prefix_records_exact (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val)
    (by simp [numericCheckerboardScheduleInitial]) clock
  dsimp only
  intro entry listed
  have seen := (List.nodup_append'.mp (partition.nodup_iff.mpr List.nodup_range)).2.1
  have subword := (List.singleton_sublist.mpr listed).flatMap (fun edit : NumericCheckerboardEdit => edit.1.2)
  have simple : entry.1.2.Nodup := seen.sublist (by
    simpa only [numericCheckerboardRecordedDarts, List.flatMap_singleton] using subword)
  obtain ⟨a, b, word⟩ := paired entry listed
  have names := record_roles entry ⟨a, b, _, _, word⟩ (records entry listed) simple
  exact ⟨names.1, names.2.1⟩

/-- Original edge identifiers occur once across the two printed lists. -/
theorem numericCheckerboardSchedule_edgeNames_nodup (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring) (root : Fin code.dartCount) :
    let history := (numericCheckerboardScheduleProgram.run (code.checkerboardMoveRows,root.val)).2
    ((history.flatMap (fun entry => entry.2.1)) ++ (history.flatMap (fun entry => entry.2.2))).Nodup := by
  let history := (numericCheckerboardScheduleProgram.run (code.checkerboardMoveRows,root.val)).2
  obtain ⟨allDarts,paired⟩ := code.numericCheckerboardSchedule_history plane colour root
  have shape (entry : NumericCheckerboardEdit) (written : entry ∈ history) :
      ∃ a b c d : ℕ, entry.1.2 = [a,b,c,d] := by
    obtain ⟨a,b,exactWord⟩ := paired entry written
    exact ⟨a,b,_,_,exactWord⟩
  have exactFields := code.numericCheckerboardScheduleRecords_exact root
  exact history_names_nodup history shape exactFields (allDarts.nodup_iff.mpr List.nodup_range)

/-- No original named edge is used in both of the printed forests. -/
theorem numericCheckerboardSchedule_forests_disjoint (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring) (root : Fin code.dartCount) :
    let history := (numericCheckerboardScheduleProgram.run (code.checkerboardMoveRows,root.val)).2
    Disjoint (code.checkerboardPrimalEdges history) (code.checkerboardDualEdges history) := by
  have apart := (List.nodup_append'.mp (code.numericCheckerboardSchedule_edgeNames_nodup plane colour root)).2.2
  exact Set.disjoint_left.mpr (fun _ left right => apart left right)

/-- Each earlier written move remains in the history after any number of further ticks. -/
theorem numericCheckerboardScheduleHistory_subset (state : NumericCheckerboardScheduleState) (clock : List Unit) :
    state.2 ⊆ (stateAfter numericCheckerboardScheduleTickProgram.run state clock).2 := by
  induction clock generalizing state with
  | nil => exact fun _ member => member
  | cons tick clock ih =>
    change state.2 ⊆ (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleTickProgram.run (state,tick)) clock).2
    rw [numericCheckerboardScheduleTickProgram_run]
    cases numericCheckerboardMoveSelectorProgram.run state.1.2 with
    | none => exact ih state
    | some address =>
      intro entry before
      apply ih (numericCheckerboardScheduleAdvance state address)
      rw [numericCheckerboardScheduleAdvance_history]
      exact List.mem_append.mpr (Or.inl before)

/-- The two edge sets are disjoint at each physical schedule prefix. -/
theorem numericCheckerboardSchedulePrefix_forests_disjoint (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring) (root : Fin code.dartCount)
    (used remaining : List Unit) (split : List.replicate code.dartCount () = used ++ remaining) :
    let history := (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val) used).2
    Disjoint (code.checkerboardPrimalEdges history) (code.checkerboardDualEdges history) := by
  let prefixState := stateAfter numericCheckerboardScheduleTickProgram.run
    (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val) used
  let finalState := stateAfter numericCheckerboardScheduleTickProgram.run prefixState remaining
  have apart := code.numericCheckerboardSchedule_forests_disjoint plane colour root
  dsimp only at apart
  rw [numericCheckerboardScheduleProgram_exact _ _ (numericCheckerboardScheduleInputBound_mapCode code root),
    show code.checkerboardMoveRows.1.length = code.dartCount from numericSuccessorTable_length _,
    split,stateAfter_append] at apart
  change Disjoint (code.checkerboardPrimalEdges finalState.2) (code.checkerboardDualEdges finalState.2) at apart
  have keeps (read : NumericCheckerboardEdit → List ℕ) :
      prefixState.2.flatMap read ⊆ finalState.2.flatMap read := by
    intro value appears
    obtain ⟨entry,listed,index⟩ := List.mem_flatMap.mp appears
    exact List.mem_flatMap.mpr ⟨entry,numericCheckerboardScheduleHistory_subset prefixState remaining listed,index⟩
  exact apart.mono (fun _ member => keeps (fun e => e.2.1) member)
    (fun _ member => keeps (fun e => e.2.2) member)

end SymPlGH.Source.MapCode
