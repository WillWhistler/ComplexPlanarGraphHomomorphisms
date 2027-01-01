module

public import SymPlGH.Problem.BlackFace.BlackFaceOccurrenceCollar
public import SymPlGH.Source.Map.MapOrbitPortListSuccessor

/-!
# Ordered ports at a selected face

The occurrence label is read at the leaving dart. Its marker edge sits
between that dart and the previous dart of the same vertex corner. The
original face order supplies the port indices, including repeated visits
to one vertex and a walk of length one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source

/-- The original dart occurrences, in the selected face's rotation order. -/
abbrev selectedFaceDarts (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount) :=
  MapCode.orbitPortList (code.facePermutation plane.1) start

/-- Attachment keys for the corners immediately before the leaving darts. -/
def selectedFaceCornerSteps (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount) :
    List (Fin code.dartCount) :=
  (selectedFaceDarts code plane start).map (code.facePermutation plane.1).symm

/-- The collar of face occurrences around a selected face. -/
abbrev SelectedFaceCollar (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount) :=
  FaceOccurrenceCollar code (selectedFaceCornerSteps code plane start)

variable {code : MapCode} {plane : code.IsPlane} {start : Fin code.dartCount}

/-- The corner steps of a selected face are distinct. -/
theorem selectedFaceCornerSteps_nodup (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount) :
    (selectedFaceCornerSteps code plane start).Nodup :=
  (MapCode.orbitPortList_nodup _ _).map (code.facePermutation plane.1).symm.injective

namespace SelectedFaceCollar

/-- Near and tip darts of the marker edge, in original leaving-dart order. -/
def port (collar : SelectedFaceCollar code plane start)
    (i : Fin (selectedFaceDarts code plane start).length) (tip : Bool) : Fin collar.map.dartCount :=
  collar.slot ((code.facePermutation plane.1).symm ((selectedFaceDarts code plane start).get i)) tip

private theorem predecessor_mem (i : Fin (selectedFaceDarts code plane start).length) :
    (code.facePermutation plane.1).symm ((selectedFaceDarts code plane start).get i) ∈
      selectedFaceCornerSteps code plane start :=
  List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩

/-- Each face-walk occurrence occupies its own numbered marker edge. -/
theorem port_index (collar : SelectedFaceCollar code plane start)
    (i : Fin (selectedFaceDarts code plane start).length) (tip : Bool) :
    (collar.port i tip).val = code.dartCount + 2 * i.val + tip.toNat := by
  rw [port,collar.slotIndex _ (predecessor_mem i)]
  have inRange : i.val < (selectedFaceCornerSteps code plane start).length := by
    simpa only [selectedFaceCornerSteps,List.length_map] using i.isLt
  have exactIndex := (selectedFaceCornerSteps_nodup code plane start).idxOf_getElem i.val inRange
  rw [show (selectedFaceCornerSteps code plane start)[i.val] =
    (code.facePermutation plane.1).symm ((selectedFaceDarts code plane start).get i) by
      simp only [selectedFaceCornerSteps,List.getElem_map,List.get_eq_getElem]] at exactIndex
  rw [exactIndex]

/-- A marker dart is distinct from every original dart. -/
theorem port_ne_old (collar : SelectedFaceCollar code plane start)
    (i : Fin (selectedFaceDarts code plane start).length) (tip : Bool) (a : Fin code.dartCount) :
    collar.port i tip ≠ collar.old a := collar.slot_ne_old (predecessor_mem i) tip a

/-- Port numbers and flags are recovered from their collar darts. -/
theorem port_inj (collar : SelectedFaceCollar code plane start)
    {i j : Fin (selectedFaceDarts code plane start).length} {p q : Bool}
    (same : collar.port i p = collar.port j q) : i = j ∧ p = q := by
  have keys := collar.slot_injective (predecessor_mem i) (predecessor_mem j) same
  have darts := (code.facePermutation plane.1).symm.injective keys.1
  exact ⟨(MapCode.orbitPortList_nodup (code.facePermutation plane.1) start).injective_get darts,keys.2⟩

/-- The two darts of one marker pair with each other. -/
theorem pairing_port (collar : SelectedFaceCollar code plane start)
    (i : Fin (selectedFaceDarts code plane start).length) (tip : Bool) :
    collar.map.pairing (collar.port i tip) = collar.port i (!tip) :=
  collar.slotPair _ (predecessor_mem i) tip

/-- The marker tip alone is a vertex. -/
theorem rotation_tip (collar : SelectedFaceCollar code plane start)
    (i : Fin (selectedFaceDarts code plane start).length) :
    collar.map.rotation (collar.port i true) = collar.port i true :=
  collar.tipFixed _ (predecessor_mem i)

/-- The near half-edge is inserted immediately before its original leaving dart. -/
theorem rotation_near (collar : SelectedFaceCollar code plane start)
    (i : Fin (selectedFaceDarts code plane start).length) :
    collar.map.rotation (collar.port i false) = collar.old ((selectedFaceDarts code plane start).get i) := by
  have step := (collar.markedStep _ (predecessor_mem i)).2.2
  change collar.map.rotation (collar.map.pairing (collar.port i true)) = _ at step
  rw [collar.pairing_port,Bool.not_true] at step
  exact step.trans (congrArg collar.old ((code.facePermutation plane.1).apply_symm_apply _))

/-- The face first visits each near dart, then its tip, then its
original leaving dart. It continues at the marker of the next occurrence. -/
theorem face_successors (collar : SelectedFaceCollar code plane start)
    (i : Fin (selectedFaceDarts code plane start).length) :
    let darts := selectedFaceDarts code plane start
    collar.map.faceRotation (collar.port i false) = collar.port i true ∧
      collar.map.faceRotation (collar.port i true) = collar.old (darts.get i) ∧
      collar.map.faceRotation (collar.old (darts.get i)) =
        collar.port ((finRotate darts.length) i) false := by
  let darts := selectedFaceDarts code plane start
  let next := (finRotate darts.length) i
  let φ := code.facePermutation plane.1
  have step := collar.markedStep _ (predecessor_mem i)
  have nextLeaving : darts.get next = φ (darts.get i) := MapCode.orbitPortList_get_rotate _ _ i
  have nextPred : φ.symm (darts.get next) = darts.get i := φ.symm_apply_eq.mpr nextLeaving
  refine ⟨step.2.1,step.2.2.trans (congrArg collar.old (φ.apply_symm_apply _)),?_⟩
  have nextVisited := (collar.markedStep _ (predecessor_mem next)).1
  change collar.map.faceRotation (collar.old (φ.symm (darts.get next))) =
    collar.slot (φ.symm (darts.get next)) false at nextVisited
  change collar.map.faceRotation (collar.old (darts.get i)) = collar.slot (φ.symm (darts.get next)) false
  simpa only [nextPred] using nextVisited

end SelectedFaceCollar
end SymPlGH.Record
