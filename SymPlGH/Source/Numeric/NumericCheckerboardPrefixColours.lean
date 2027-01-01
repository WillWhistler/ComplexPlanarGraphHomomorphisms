module

public import SymPlGH.Source.Numeric.NumericCheckerboardCutColours

/-!
# Original checkerboard bits along the numbered schedule

At each tick the local retained-address map composes with the current
original-address map. This same composition reads both
checkerboard bits throughout the schedule.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold

variable {source : MapCode} {well : source.WellFormed}
variable (original : (source.componentPermutationSystem well).CheckerboardColouring)

/-- The face bit at the printed root is read at its exact original
dart address. The empty map has no live root. -/
def CheckerboardRootBit (bit : Bool) (out : NumericDegreeTwoUpdate) : Prop :=
  out.2.1.1 = [] ∨
    ∃ d : Fin source.dartCount, d.val = out.1[out.2.2]?.getD 0 ∧ original.faceColour d = bit

private theorem cut_keeps_rootColour {current : MapCode} {valid : current.WellFormed}
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring) (oldRoot : Fin current.dartCount)
    (out : NumericDegreeTwoUpdate) (faceCut : CheckerboardCutRootFace valid oldRoot out)
    {next : MapCode} (plane : next.IsPlane) (root : Fin next.dartCount)
    (nextColour : (next.componentPermutationSystem plane.1).CheckerboardColouring)
    (retained : Fin next.dartCount → Fin current.dartCount)
    (rows : out.2.1 = next.checkerboardMoveRows) (rootRead : root.val = out.2.2)
    (reads : ∀ d, (retained d).val = out.1[d.val]?.getD 0 ∧
      nextColour.faceColour d = colour.faceColour (retained d)) :
    nextColour.faceColour root = colour.faceColour oldRoot := by
  obtain ⟨other,otherRows,shape⟩ := faceCut
  have same := checkerboardMoveRows_injective (otherRows.symm.trans rows)
  subst other
  rcases shape with ⟨empty,_⟩ | ⟨_,otherRoot,_,otherRetained,otherRootRead,_,readOther,anchor,before,after⟩
  · exact (Nat.ne_of_gt plane.2.1 empty).elim
  · have sameRoot : otherRoot = root := Fin.ext (otherRootRead.trans rootRead.symm)
    subst otherRoot
    have sameAnchor : otherRetained anchor = retained anchor := Fin.ext ((readOther anchor).trans (reads anchor).1.symm)
    rw [sameAnchor] at before
    exact (nextColour.sameColour_of_sameFace after).trans
      ((reads anchor).2.trans (colour.sameColour_of_sameFace before))

private theorem advance_colours (state : NumericCheckerboardScheduleState)
    {current : MapCode} {valid : current.WellFormed}
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (root : Fin current.dartCount) (rootRead : root.val = state.1.2.2)
    (live : state.1.2.1.1 ≠ []) (origin : Fin current.dartCount → Fin source.dartCount)
    (before : ∀ d, (origin d).val = state.1.1[d.val]?.getD 0 ∧
      colour.shore d = original.shore (origin d) ∧
      colour.faceColour d = original.faceColour (origin d))
    (move : NumericCheckerboardMoveAddress)
    (cut : CheckerboardCutColours colour (numericCheckerboardLocalCut state.1.2.1 state.1.2.2 move))
    (faceCut : CheckerboardCutRootFace valid root (numericCheckerboardLocalCut state.1.2.1 state.1.2.2 move)) :
    let after := (numericCheckerboardScheduleAdvance state move).1
    CheckerboardCutColours original after ∧
      ∀ bit, CheckerboardRootBit original bit state.1 → CheckerboardRootBit original bit after := by
  let out := numericCheckerboardLocalCut state.1.2.1 state.1.2.2 move
  obtain ⟨next,rows,after⟩ := cut
  rcases after with ⟨empty,zero⟩ | ⟨plane,newRoot,nextColour,retained,newRootRead,length,reads⟩
  · refine ⟨⟨next,rows,Or.inl ⟨empty,zero⟩⟩,fun _ _ => Or.inl ?_⟩
    apply List.length_eq_zero_iff.mp
    change out.2.1.1.length = 0
    rw [rows,numericSuccessorTable_length,empty]
  · have afterAddress (d : Fin next.dartCount) :=
      source.checkerboardForest_advance_address state current origin
        (fun i => (before i).1) move retained out.1 length rfl (fun i => (reads i).1) d
    refine ⟨⟨next,rows,Or.inr ⟨plane,newRoot,nextColour,origin ∘ retained,newRootRead,?_,?_⟩⟩,?_⟩
    · change (out.1.map (fun d => state.1.1[d]?.getD 0)).length = next.dartCount
      rw [List.length_map]
      exact length
    · exact fun d => ⟨afterAddress d,(reads d).2.1.trans (before (retained d)).2.1,
        (reads d).2.2.trans (before (retained d)).2.2⟩
    · intro bit ink
      have oldBit : original.faceColour (origin root) = bit := by
        rcases ink with empty | ⟨d,number,dBit⟩
        · exact (live empty).elim
        · have same : origin root = d :=
            Fin.ext ((before root).1.trans ((congrArg (fun n => state.1.1[n]?.getD 0) rootRead).trans number.symm))
          rw [same]
          exact dBit
      have sameBit := cut_keeps_rootColour colour root out faceCut plane newRoot nextColour retained
        rows newRootRead (fun d => ⟨(reads d).1,(reads d).2.2⟩)
      refine Or.inr ⟨origin (retained newRoot),?_,?_⟩
      · change (origin (retained newRoot)).val =
          (numericCheckerboardScheduleAdvance state move).1.1[out.2.2]?.getD 0
        rw [← newRootRead]
        exact afterAddress newRoot
      · exact ((reads newRoot).2.2.trans (before (retained newRoot)).2.2).symm.trans
          (sameBit.trans ((before root).2.2.trans oldBit))

private theorem fold_colours (state : NumericCheckerboardScheduleState)
    (before : CheckerboardCutColours original state.1) (clock : List Unit) :
    let after := (stateAfter numericCheckerboardScheduleTickProgram.run state clock).1
    CheckerboardCutColours original after ∧
      ∀ bit, CheckerboardRootBit original bit state.1 → CheckerboardRootBit original bit after := by
  induction clock generalizing state with
  | nil => exact ⟨before,fun _ marked => marked⟩
  | cons tick clock ih =>
    let after := (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleTickProgram.run (state,tick)) clock).1
    change CheckerboardCutColours original after ∧
      ∀ bit, CheckerboardRootBit original bit state.1 → CheckerboardRootBit original bit after
    obtain ⟨current,rows,shape⟩ := before
    rcases shape with ⟨none,zero⟩ | ⟨plane,root,colour,origin,rootRead,length,reads⟩
    · have empty : state.1.2.1.1 = [] := by
        apply List.length_eq_zero_iff.mp
        rw [rows,numericSuccessorTable_length,none]
      dsimp only [after]
      rw [numericCheckerboardScheduleTickProgram_empty state empty tick]
      exact ih state ⟨current,rows,Or.inl ⟨none,zero⟩⟩
    · obtain ⟨kind,number,inside,selected,eligible⟩ :=
        current.numericCheckerboardMoveSelector_total plane colour root
      let d : Fin current.dartCount := ⟨number,inside⟩
      let move : NumericCheckerboardMoveAddress := (kind,number)
      have selectedHere : numericCheckerboardMoveSelectorProgram.run state.1.2 = some move := by
        rw [show state.1.2 = (current.checkerboardMoveRows,root.val) from Prod.ext rows rootRead.symm]
        exact selected
      have cut : CheckerboardCutColours colour (numericCheckerboardLocalCut state.1.2.1 state.1.2.2 move) := by
        rw [rows,← rootRead]
        exact numericCheckerboardLocalCut_colours plane colour kind (dart := d) eligible
      have faceCut : CheckerboardCutRootFace plane.1 root
          (numericCheckerboardLocalCut state.1.2.1 state.1.2.2 move) := by
        rw [rows,← rootRead]
        exact numericCheckerboardLocalCut_rootFace plane colour kind (dart := d) eligible
      have live : state.1.2.1.1 ≠ [] := by
        intro empty
        have size := congrArg List.length empty
        rw [rows,numericSuccessorTable_length,List.length_nil] at size
        exact Nat.ne_of_gt plane.2.1 size
      dsimp only [after]
      rw [numericCheckerboardScheduleTickProgram_run,selectedHere]
      have step := advance_colours original state colour root rootRead live origin reads move cut faceCut
      have rest := ih _ step.1
      exact ⟨rest.1,fun bit marked => rest.2 bit (step.2 bit marked)⟩

private theorem numericCheckerboardSchedulePrefix_colourReads (source : MapCode) (plane : source.IsPlane)
    (colour : (source.componentPermutationSystem plane.1).CheckerboardColouring)
    (root : Fin source.dartCount) (clock : List Unit) :
    let after := (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial source.checkerboardMoveRows root.val) clock).1
    CheckerboardCutColours colour after ∧ CheckerboardRootBit colour (colour.faceColour root) after := by
  let start := numericCheckerboardScheduleInitial source.checkerboardMoveRows root.val
  have length : start.1.1.length = source.dartCount := by
    simp [start,numericCheckerboardScheduleInitial]
  have placement := (source.checkerboardForestRead_initial plane.1 root.val).address
  have all := fold_colours colour start
    ⟨source,rfl,Or.inr ⟨plane,root,colour,id,rfl,length,fun d => ⟨placement d,rfl,rfl⟩⟩⟩ clock
  exact ⟨all.1,all.2 _ (Or.inr ⟨root,placement root,rfl⟩)⟩

/-- The cut's surviving original address, the shore bit and the
face bit agree at every prefix of the actual numbered schedule. -/
theorem numericCheckerboardSchedulePrefix_colours (source : MapCode) (plane : source.IsPlane)
    (colour : (source.componentPermutationSystem plane.1).CheckerboardColouring)
    (root : Fin source.dartCount) (clock : List Unit) :
    CheckerboardCutColours colour (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial source.checkerboardMoveRows root.val) clock).1 :=
  (numericCheckerboardSchedulePrefix_colourReads source plane colour root clock).1

/-- The marked outside face keeps its original face bit at every
live prefix of the numbered schedule. -/
theorem numericCheckerboardSchedulePrefix_rootBit (source : MapCode) (plane : source.IsPlane)
    (colour : (source.componentPermutationSystem plane.1).CheckerboardColouring)
    (root : Fin source.dartCount) (clock : List Unit) :
    CheckerboardRootBit colour (colour.faceColour root) (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial source.checkerboardMoveRows root.val) clock).1 :=
  (numericCheckerboardSchedulePrefix_colourReads source plane colour root clock).2

/-- In the printed rows, the original address of the live root has
the preserved outside face bit. -/
theorem CheckerboardRootBit.on_rows {out : NumericDegreeTwoUpdate} {bit : Bool}
    (marked : CheckerboardRootBit original bit out)
    {current : MapCode} (plane : current.IsPlane) (root : Fin current.dartCount)
    (rows : out.2.1 = current.checkerboardMoveRows) (rootRead : root.val = out.2.2)
    (origin : Fin current.dartCount → Fin source.dartCount)
    (addresses : ∀ d, (origin d).val = out.1[d.val]?.getD 0) :
    original.faceColour (origin root) = bit := by
  rcases marked with empty | ⟨d,number,dBit⟩
  · have size := congrArg List.length empty
    rw [rows,numericSuccessorTable_length,List.length_nil] at size
    exact (Nat.ne_of_gt plane.2.1 size).elim
  · rw [show origin root = d from Fin.ext ((addresses root).trans
      ((congrArg (fun n => out.1[n]?.getD 0) rootRead).trans number.symm))]
    exact dBit

/-- Any map and origin map reading those same printed rows admits
the inherited colour, independent of the witnesses used to read it. -/
theorem CheckerboardCutColours.on_rows {out : NumericDegreeTwoUpdate}
    (inherited : CheckerboardCutColours original out)
    {current : MapCode} (plane : current.IsPlane)
    (rows : out.2.1 = current.checkerboardMoveRows)
    (origin : Fin current.dartCount → Fin source.dartCount)
    (addresses : ∀ d, (origin d).val = out.1[d.val]?.getD 0) :
    ∃ colour : (current.componentPermutationSystem plane.1).CheckerboardColouring, ∀ d,
      colour.shore d = original.shore (origin d) ∧
      colour.faceColour d = original.faceColour (origin d) := by
  obtain ⟨next,nextRows,shape⟩ := inherited
  have equal := checkerboardMoveRows_injective (nextRows.symm.trans rows)
  subst next
  rcases shape with ⟨none,_⟩ | ⟨_,_,colour,retained,_,_,reads⟩
  · exact False.elim ((Nat.ne_of_gt plane.2.1) none)
  · exact ⟨colour,fun d => by
      rw [show origin d = retained d from Fin.ext ((addresses d).trans (reads d).1.symm)]
      exact (reads d).2⟩

end SymPlGH.Source.MapCode
