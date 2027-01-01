module

public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleTermination

/-!
# Retired and surviving original dart names in the schedule

The retained row and the edit use the same original numbering.
At each cut the original names in its recorded four-dart word are
removed from the active crosswalk. Retention never renames a dart.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericCheckerboardScheduleOriginTrace.readNumber (row : List ℕ) (i : ℕ) := row[i]?.getD 0
open NumericCheckerboardScheduleOriginTrace

/-- The ordered physical addresses of one cut in the input map. -/
def numericCheckerboardRetiredOriginalDarts (state : NumericCheckerboardScheduleState)
    (address : NumericCheckerboardMoveAddress) : List ℕ :=
  (numericCheckerboardErased state.1.2.1 address).map (readNumber state.1.1)

/-- Each move retires four original darts. -/
@[simp] theorem numericCheckerboardRetiredOriginalDarts_length (state : NumericCheckerboardScheduleState)
    (address : NumericCheckerboardMoveAddress) :
    (numericCheckerboardRetiredOriginalDarts state address).length = 4 := by
  simp [numericCheckerboardRetiredOriginalDarts]

/-- Advancing the schedule appends the move to the history. -/
theorem numericCheckerboardScheduleAdvance_history (state : NumericCheckerboardScheduleState)
    (address : NumericCheckerboardMoveAddress) :
    (numericCheckerboardScheduleAdvance state address).2 =
      state.2 ++ [numericCheckerboardEdit address.1 (numericCheckerboardRetiredOriginalDarts state address)] := rfl

/-- After a move, the origins are the original names of the surviving darts. -/
theorem numericCheckerboardScheduleAdvance_origins (state : NumericCheckerboardScheduleState)
    (address : NumericCheckerboardMoveAddress) :
    (numericCheckerboardScheduleAdvance state address).1.1 =
      (dartCrosswalk state.1.2.1.1.length (numericCheckerboardErased state.1.2.1 address)).map
        (readNumber state.1.1) := by
  change (numericCheckerboardLocalCut state.1.2.1 state.1.2.2 address).1.map (readNumber state.1.1) = _
  rw [numericCheckerboardLocalCut_origins]

private theorem readNumber_eq {row : List ℕ} {i : ℕ} (fits : i < row.length) :
    readNumber row i = row[i] := by
  change row[i]?.getD 0 = row[i]
  rw [List.getElem?_eq_getElem fits]
  rfl

private theorem readNumber_injectiveWithin {row : List ℕ} (distinct : row.Nodup) {i j : ℕ}
    (left : i < row.length) (right : j < row.length) (same : readNumber row i = readNumber row j) : i = j := by
  rw [readNumber_eq left,readNumber_eq right] at same
  exact (distinct.getElem_inj_iff).mp same

/-- The surviving origins are distinct. -/
theorem numericCheckerboardScheduleAdvance_origins_nodup (state : NumericCheckerboardScheduleState)
    (address : NumericCheckerboardMoveAddress) (aligned : state.1.1.length = state.1.2.1.1.length)
    (distinct : state.1.1.Nodup) : (numericCheckerboardScheduleAdvance state address).1.1.Nodup := by
  rw [numericCheckerboardScheduleAdvance_origins]
  apply (List.nodup_map_iff_inj_on (dartCrosswalk_nodup _ _)).mpr
  intro i iKept j jKept equal
  exact readNumber_injectiveWithin distinct (aligned.symm ▸ (mem_dartCrosswalk.mp iKept).1)
    (aligned.symm ▸ (mem_dartCrosswalk.mp jKept).1) equal

/-- The next crosswalk retains exactly the old original names other
than the four recorded for this edit. -/
theorem numericCheckerboardScheduleAdvance_mem_origins (state : NumericCheckerboardScheduleState)
    (address : NumericCheckerboardMoveAddress) (aligned : state.1.1.length = state.1.2.1.1.length)
    (distinct : state.1.1.Nodup)
    (displayed : ∀ i ∈ numericCheckerboardErased state.1.2.1 address, i < state.1.2.1.1.length) (o : ℕ) :
    o ∈ (numericCheckerboardScheduleAdvance state address).1.1 ↔
      o ∈ state.1.1 ∧ o ∉ numericCheckerboardRetiredOriginalDarts state address := by
  rw [numericCheckerboardScheduleAdvance_origins,List.mem_map]
  constructor
  · rintro ⟨i,kept,rfl⟩
    obtain ⟨iFits,still⟩ := mem_dartCrosswalk.mp kept
    have iFits' : i < state.1.1.length := aligned.symm ▸ iFits
    refine ⟨readNumber_eq iFits' ▸ List.getElem_mem iFits',?_⟩
    intro retired
    obtain ⟨j,gone,eq⟩ := List.mem_map.mp retired
    have same := readNumber_injectiveWithin distinct (aligned.symm ▸ displayed j gone) iFits' eq
    exact still (same ▸ gone)
  · rintro ⟨member,notRetired⟩
    obtain ⟨i,iFits,equal⟩ := List.mem_iff_getElem.mp member
    have read : readNumber state.1.1 i = o := (readNumber_eq iFits).trans equal
    have still : i ∉ numericCheckerboardErased state.1.2.1 address :=
      fun gone => notRetired (List.mem_map.mpr ⟨i,gone,read⟩)
    exact ⟨i,mem_dartCrosswalk.mpr ⟨aligned ▸ iFits,still⟩,read⟩

/-- The erased roster on a genuine map reads the selected original
centre and its mate pair, with the face successor at a bigon. -/
theorem numericCheckerboardErased_mapCode (code : MapCode) (kind : Fin 3) (dart : Fin code.dartCount) :
    let next := if kind = 1 then code.faceRotation dart else code.rotation dart
    numericCheckerboardErased (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing)
        (kind,dart.val) =
      [dart.val,next.val,(code.pairing dart).val,(code.pairing next).val] := by
  by_cases bigon : kind = 1
  · simp only [numericCheckerboardErased,ite_eq_left bigon,numericMapFaceTable_mapCode,
      numericDegreeTwoErased,numericSuccessorTable_getD]
  · simp only [numericCheckerboardErased,ite_eq_right bigon,numericDegreeTwoErased,numericSuccessorTable_getD]

/-- The darts erased by a move are below the dart count. -/
theorem numericCheckerboardErased_mapCode_bounded (code : MapCode) (kind : Fin 3) (dart : Fin code.dartCount) :
    ∀ i ∈ numericCheckerboardErased (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing)
      (kind,dart.val), i < code.dartCount := by
  intro i displayed
  rw [numericCheckerboardErased_mapCode] at displayed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at displayed
  rcases displayed with rfl | rfl | rfl | rfl <;> exact Fin.isLt _

private theorem cut_erased_nodup (map : NumericCheckerboardMap) (root : ℕ)
    (address : NumericCheckerboardMoveAddress)
    (displayed : ∀ i ∈ numericCheckerboardErased map address, i < map.1.length)
    (lost : (numericCheckerboardLocalCut map root address).2.1.1.length + 4 = map.1.length) :
    (numericCheckerboardErased map address).Nodup := by
  let erased := numericCheckerboardErased map address
  let kept := dartCrosswalk map.1.length erased
  have asSet : kept.toFinset = Finset.range map.1.length \ erased.toFinset := by
    ext i
    simp [kept]
  have subset : erased.toFinset ⊆ Finset.range map.1.length := by
    intro i member
    exact Finset.mem_range.mpr (displayed i (List.mem_toFinset.mp member))
  have keptCard : kept.toFinset.card = kept.length := List.toFinset_card_of_nodup (dartCrosswalk_nodup _ _)
  have card : kept.length + erased.toFinset.card = map.1.length := by
    rw [← keptCard,asSet]
    exact (Finset.card_sdiff_add_card_eq_card subset).trans (Finset.card_range _)
  rw [(numericCheckerboardLocalCut_shape map root address).rotationLength,
    numericCheckerboardLocalCut_origins] at lost
  change kept.length + 4 = map.1.length at lost
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (erased : Multiset ℕ))).mp
  change erased.toFinset.card = erased.length
  have width : erased.length = 4 := numericCheckerboardErased_length map address
  exact (Nat.add_left_cancel (card.trans lost.symm)).trans width.symm

/-- The survivor list and the four recorded input darts partition the
literal preceding original-coordinate row, each with multiplicity one. -/
theorem numericCheckerboardScheduleAdvance_partition (state : NumericCheckerboardScheduleState)
    (address : NumericCheckerboardMoveAddress) (aligned : state.1.1.length = state.1.2.1.1.length)
    (distinct : state.1.1.Nodup)
    (displayed : ∀ i ∈ numericCheckerboardErased state.1.2.1 address, i < state.1.2.1.1.length)
    (lost : (numericCheckerboardLocalCut state.1.2.1 state.1.2.2 address).2.1.1.length + 4 = state.1.2.1.1.length) :
    ((numericCheckerboardScheduleAdvance state address).1.1 ++ numericCheckerboardRetiredOriginalDarts state address).Perm
      state.1.1 := by
  have retiredDistinct : (numericCheckerboardRetiredOriginalDarts state address).Nodup := by
    unfold numericCheckerboardRetiredOriginalDarts
    apply (List.nodup_map_iff_inj_on (cut_erased_nodup state.1.2.1 state.1.2.2 address displayed lost)).mpr
    intro i iListed j jListed equal
    exact readNumber_injectiveWithin distinct (aligned.symm ▸ displayed i iListed)
      (aligned.symm ▸ displayed j jListed) equal
  have keptDistinct := numericCheckerboardScheduleAdvance_origins_nodup state address aligned distinct
  have separated : List.Disjoint (numericCheckerboardScheduleAdvance state address).1.1
      (numericCheckerboardRetiredOriginalDarts state address) := by
    intro i live retired
    exact ((numericCheckerboardScheduleAdvance_mem_origins state address aligned distinct displayed i).mp live).2 retired
  apply (List.perm_ext_iff_of_nodup (List.nodup_append'.mpr ⟨keptDistinct,retiredDistinct,separated⟩) distinct).mpr
  intro i
  have stays := numericCheckerboardScheduleAdvance_mem_origins state address aligned distinct displayed i
  rw [List.mem_append,stays]
  constructor
  · rintro (⟨old,_⟩ | lost)
    · exact old
    · obtain ⟨j,listed,rfl⟩ := List.mem_map.mp lost
      have bound : j < state.1.1.length := aligned.symm ▸ displayed j listed
      rw [readNumber_eq bound]
      exact List.getElem_mem bound
  · intro old
    by_cases retired : i ∈ numericCheckerboardRetiredOriginalDarts state address
    · exact Or.inr retired
    · exact Or.inl ⟨old,retired⟩

/-- The concatenation of all four-dart recording words in a history. -/
def numericCheckerboardRecordedDarts (history : List NumericCheckerboardEdit) : List ℕ :=
  history.flatMap (fun edit => edit.1.2)

/-- Every original address occurs exactly once across the current
crosswalk and the history, whenever it did so at the starting state. -/
theorem numericCheckerboardSchedulePrefix_sourcePartition
    {Valid : NumericCheckerboardMap × ℕ → Prop}
    (sourceRows : ∀ rooted, Valid rooted → ∃ code : MapCode,
      rooted.1 = (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing))
    (move : ∀ rooted, Valid rooted → rooted.1.1 ≠ [] →
      ∃ address, numericCheckerboardMoveSelectorProgram.run rooted = some address ∧
        Valid (numericCheckerboardLocalCut rooted.1 rooted.2 address).2 ∧
        (numericCheckerboardLocalCut rooted.1 rooted.2 address).2.1.1.length + 4 = rooted.1.1.length)
    (state : NumericCheckerboardScheduleState) (valid : Valid state.1.2)
    (aligned : state.1.1.length = state.1.2.1.1.length) (distinct : state.1.1.Nodup) (clock : List Unit) :
    let after := stateAfter numericCheckerboardScheduleTickProgram.run state clock
    (after.1.1 ++ numericCheckerboardRecordedDarts after.2).Perm
      (state.1.1 ++ numericCheckerboardRecordedDarts state.2) := by
  induction clock generalizing state with
  | nil => exact List.Perm.refl _
  | cons tick clock ih =>
    change
      let after := stateAfter numericCheckerboardScheduleTickProgram.run
        (numericCheckerboardScheduleTickProgram.run (state,tick)) clock
      (after.1.1 ++ numericCheckerboardRecordedDarts after.2).Perm
        (state.1.1 ++ numericCheckerboardRecordedDarts state.2)
    by_cases empty : state.1.2.1.1 = []
    · rw [numericCheckerboardScheduleTickProgram_empty state empty tick]
      exact ih state valid aligned distinct
    · obtain ⟨address,selected,nextLegal,lost⟩ := move _ valid empty
      let next := numericCheckerboardScheduleAdvance state address
      have displayed : ∀ i ∈ numericCheckerboardErased state.1.2.1 address, i < state.1.2.1.1.length := by
        obtain ⟨code,rows⟩ := sourceRows state.1.2 valid
        have inside := (numericCheckerboardMoveSelectorProgram_some state.1.2.1 state.1.2.2 selected).1
        have bound : address.2 < code.dartCount := by
          simpa only [rows,numericSuccessorTable_length] using inside
        rw [rows,numericSuccessorTable_length]
        exact numericCheckerboardErased_mapCode_bounded code address.1 ⟨address.2,bound⟩
      have nextAligned : next.1.1.length = next.1.2.1.1.length := by
        simp only [next,numericCheckerboardScheduleAdvance,List.length_map]
        exact (numericCheckerboardLocalCut_shape state.1.2.1 state.1.2.2 address).rotationLength.symm
      have nextDistinct := numericCheckerboardScheduleAdvance_origins_nodup state address aligned distinct
      have partition := numericCheckerboardScheduleAdvance_partition state address aligned distinct displayed lost
      rw [numericCheckerboardScheduleTickProgram_run,selected]
      apply (ih next nextLegal nextAligned nextDistinct).trans
      have record : numericCheckerboardRecordedDarts next.2 =
          numericCheckerboardRecordedDarts state.2 ++ numericCheckerboardRetiredOriginalDarts state address := by
        simp only [next,numericCheckerboardScheduleAdvance_history,numericCheckerboardRecordedDarts,
          List.flatMap_append,List.flatMap_singleton]
        rfl
      rw [record]
      refine (List.perm_append_comm.append_left next.1.1).trans ?_
      rw [← List.append_assoc]
      exact partition.append_right _

end SymPlGH.Source
