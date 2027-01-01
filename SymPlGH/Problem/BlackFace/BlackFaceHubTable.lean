module

public import SymPlGH.Problem.BlackFace.BlackFaceHubPresentation
public import SymPlGH.Bridge.MarkerLeafNumericTables

/-!
# The numbered tip rotation of a face hub

The hub keeps both darts of each marker edge. Only the odd marker
offsets change their successor. They go to the preceding occurrence,
with wraparound at the first tip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian

/-- Numeric rotation row of an original or marker dart. -/
def faceHubRotationValue (original width dart current : ℕ) : ℕ :=
  if dart < original then current else
    let offset := dart - original
    let occurrence := offset / 2
    if offset % 2 = 1 then
      let previous := if occurrence = 0 then width - 1 else occurrence - 1
      original + (previous+previous+1)
    else current

namespace SelectedFaceCollar

variable {code : MapCode} {plane : code.IsPlane} {start : Fin code.dartCount}
variable (collar : SelectedFaceCollar code plane start)

/-- The arithmetic row has the same successor as the planar tip
rotation, at every exact address of the collared map. -/
theorem faceHubRotationValue_exact (rotation : Fin collar.map.dartCount → Fin collar.map.dartCount)
    (reverse : ∀ i : FaceIndex code plane start, rotation (collar.port i true) =
      collar.port ((finRotate (selectedFaceDarts code plane start).length).symm i) true)
    (untouched : ∀ x, (∀ i : FaceIndex code plane start, x ≠ collar.port i true) →
      rotation x = collar.map.rotation x)
    (dart : Fin collar.map.dartCount) :
    faceHubRotationValue code.dartCount (selectedFaceDarts code plane start).length
      dart.val (collar.map.rotation dart).val = (rotation dart).val := by
  let width := (selectedFaceDarts code plane start).length
  by_cases old : dart.val < code.dartCount
  · rw [faceHubRotationValue,ite_eq_left old,untouched]
    intro i eq
    have indices := congrArg Fin.val eq
    rw [collar.port_index] at indices
    omega
  · let offset := dart.val - code.dartCount
    have length : collar.map.dartCount = code.dartCount + 2 * width := by
      simpa only [selectedFaceCornerSteps,List.length_map] using collar.count
    have position : offset / 2 < width := by
      have inside : dart.val < code.dartCount + 2 * width :=
        lt_of_lt_of_le dart.isLt (le_of_eq length)
      dsimp only [offset]
      omega
    let i : FaceIndex code plane start := ⟨offset/2,position⟩
    by_cases tip : offset % 2 = 1
    · have isTip : dart = collar.port i true := by
        apply Fin.ext
        rw [collar.port_index]
        change dart.val = code.dartCount + 2 * (offset/2) + 1
        dsimp only [offset] at *
        omega
      have prev : (((finRotate width).symm i).val) =
          if i.val = 0 then width - 1 else i.val - 1 := by
        rw [finRotate_symm_eq_cyclicPredecessorIndex]
        rfl
      unfold faceHubRotationValue
      rw [ite_eq_right old]
      change (if offset % 2 = 1 then
        code.dartCount + ((if i.val = 0 then width-1 else i.val-1) +
          (if i.val = 0 then width-1 else i.val-1) + 1)
        else (collar.map.rotation dart).val) = _
      rw [ite_eq_left tip,isTip,reverse,collar.port_index]
      change _ = code.dartCount + 2 * ((finRotate width).symm i).val + 1
      rw [prev]
      omega
    · have isNear : dart = collar.port i false := by
        apply Fin.ext
        rw [collar.port_index]
        change dart.val = code.dartCount + 2 * (offset/2) + 0
        dsimp only [offset] at *
        omega
      have fixed : rotation dart = collar.map.rotation dart := untouched _ (fun j eq => by
        have wrong := (collar.port_inj (isNear.symm.trans eq)).2
        cases wrong)
      unfold faceHubRotationValue
      rw [ite_eq_right old]
      change (if offset % 2 = 1 then _ else (collar.map.rotation dart).val) = _
      rw [ite_eq_right tip,fixed]

/-- The complete printed rotation is the numbered hub rotation. -/
theorem faceHubRotationRow_exact (rotation : Fin collar.map.dartCount → Fin collar.map.dartCount)
    (reverse : ∀ i : FaceIndex code plane start, rotation (collar.port i true) =
      collar.port ((finRotate (selectedFaceDarts code plane start).length).symm i) true)
    (untouched : ∀ x, (∀ i : FaceIndex code plane start, x ≠ collar.port i true) →
      rotation x = collar.map.rotation x) :
    (markerMapNumericTables collar.map).1.mapIdx (faceHubRotationValue
      code.dartCount (selectedFaceDarts code plane start).length) =
      (markerMapNumericTables (collar.withRotation rotation)).1 := by
  change (numericSuccessorTable collar.map.rotation).mapIdx _ = numericSuccessorTable rotation
  apply List.ext_getElem
  · simp only [List.length_mapIdx,numericSuccessorTable_length]
  · intro i _ inside
    let dart : Fin collar.map.dartCount := ⟨i,by simpa only [numericSuccessorTable_length] using inside⟩
    simp only [List.getElem_mapIdx,numericSuccessorTable,List.getElem_ofFn]
    exact collar.faceHubRotationValue_exact rotation reverse untouched dart

end SelectedFaceCollar
end SymPlGH.Record
