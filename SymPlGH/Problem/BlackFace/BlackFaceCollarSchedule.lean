module

public import SymPlGH.Problem.BlackFace.BlackFaceCollarOrder
public import SymPlGH.Bridge.MarkerLeafNumericFold

/-!
# Numbered schedule for a face collar

The anchor of a marked face step is its opposite dart. All earlier
attachments preserve the original dart indices. The same finite list
of anchors therefore controls the numbered table writer at every prefix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge

/-- The successor step of the collar uses an original anchor address. -/
def faceMarkerSchedule (base : MapCode) (word : List (Fin base.dartCount)) : MapCode.MarkerLeafSchedule :=
  fun i current => (word[i]?).bind fun step =>
    if inRange : (base.pairing step).val < current.dartCount then
      some ⟨(base.pairing step).val,inRange⟩
    else none

private theorem faceMarkerSchedule_step (base : MapCode) (word : List (Fin base.dartCount))
    (i : ℕ) (inside : i < word.length) (current : MapCode)
    (inRange : (base.pairing word[i]).val < current.dartCount) :
    faceMarkerSchedule base word i current = some ⟨(base.pairing word[i]).val,inRange⟩ := by
  simp only [faceMarkerSchedule,List.getElem?_eq_getElem inside,Option.bind_some,dite_eq_left inRange]

/-- Every printed schedule prefix is the certified collar of the
corresponding original face-walk prefix, with the same dart numbering. -/
theorem exists_scheduledFaceCollarPrefix (base : MapCode) (plane : base.IsPlanar)
    (word : List (Fin base.dartCount)) (distinct : word.Nodup)
    (count : ℕ) (bounded : count ≤ word.length) :
    ∃ collar : FaceOccurrenceCollar base (word.take count),
      collar.map = (faceMarkerSchedule base word).build count base := by
  induction count with
  | zero =>
    simp only [List.take_zero]
    refine ⟨{
      map := base
      plane := plane
      old := Function.Embedding.refl _
      slot := fun d _ => d
      count := by simp
      oldIndex := fun _ => rfl
      slotIndex := by simp
      oldPair := fun _ => rfl
      slotPair := by simp
      tipFixed := by simp
      markedStep := by simp
      unmarkedStep := fun _ _ => rfl },rfl⟩
  | succ count ih =>
    have inside : count < word.length := by omega
    obtain ⟨prior,read⟩ := ih (by omega)
    let step := word[count]
    have split : word.take (count+1) = word.take count ++ [step] := List.take_succ_eq_append_getElem inside
    have fresh : step ∉ word.take count := by
      have prefixDistinct := distinct.take (i := count+1)
      rw [split] at prefixDistinct
      exact fun used => (List.nodup_append.mp prefixDistinct).2.2 step used step (by simp) rfl
    have inRange : (base.pairing step).val < prior.map.dartCount := by
      exact (prior.oldIndex (base.pairing step)) ▸ (prior.old (base.pairing step)).isLt
    have site : faceMarkerSchedule base word count prior.map = some (prior.old (base.pairing step)) := by
      refine (faceMarkerSchedule_step base word count inside prior.map inRange).trans ?_
      exact congrArg some (Fin.ext (prior.oldIndex _).symm)
    rw [split]
    refine ⟨prior.appendStep step fresh plane.1,?_⟩
    change prior.map.attachMarkerLeaf (prior.old (base.pairing step)) = _
    rw [MapCode.MarkerLeafSchedule.build,← read]
    dsimp only
    rw [site]

/-- The original map supplies every numbered anchor in the fixed
control word. No address is read from an untrusted intermediate map. -/
theorem faceMarkerSchedule_controls (base : MapCode) (word : List (Fin base.dartCount)) :
    markerLeafScheduleControls (faceMarkerSchedule base word) base word.length =
      word.map fun step => (true,(base.pairing step).val) := by
  rw [markerLeafScheduleControls_eq_ofFn]
  conv_rhs => rw [← List.ofFn_get word,List.map_ofFn]
  apply congrArg (List.ofFn (n := word.length))
  funext i
  have inRange : (base.pairing (word.get i)).val <
      ((faceMarkerSchedule base word).build i.val base).dartCount := by
    rw [MapCode.MarkerLeafSchedule.build_dartCount]
    have := (base.pairing (word.get i)).isLt
    omega
  rw [faceMarkerSchedule_step base word i.val i.isLt _ inRange]
  rfl

/-- The whole marked face is realized by the literal marker-control
fold, with two fresh darts per selected occurrence. -/
theorem exists_selectedFaceCollar_of_markerControls
    (base : MapCode) (plane : base.IsPlane) (start : Fin base.dartCount) :
    ∃ collar : SelectedFaceCollar base plane start,
      markerLeafNumericSourceProgram.run
        (markerMapNumericTables base,
          (selectedFaceCornerSteps base plane start).map (fun step => (true,(base.pairing step).val))) =
      markerMapNumericTables collar.map := by
  let word := selectedFaceCornerSteps base plane start
  have planar := (base.isPlanar_iff_isPlane_of_connected plane.2.2.1 plane.2.1).mpr plane
  have exactBuild := exists_scheduledFaceCollarPrefix base planar word
    (selectedFaceCornerSteps_nodup base plane start) word.length le_rfl
  rw [List.take_length] at exactBuild
  obtain ⟨collar,read⟩ := exactBuild
  refine ⟨collar,?_⟩
  change markerLeafNumericSourceProgram.run
    (markerMapNumericTables base,word.map (fun step => (true,(base.pairing step).val))) = _
  rw [← faceMarkerSchedule_controls,markerLeafNumericSourceProgram_correct _ _ planar,read]

end SymPlGH.Record
