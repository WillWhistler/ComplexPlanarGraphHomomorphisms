module

public import SymPlGH.Source.Map.MapMarkerLeafFace

/-!
# Occurrence-indexed planar face collars

A marker leaf is attached in the corner traversed by each named
face step. Original darts keep their indices. The face successor
visits the two new darts of that step before resuming the old walk.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source
open scoped Classical

/-- Exact extension of an occurrence word. The two slot darts are
the near end and the tip of a fresh pendant edge. -/
structure FaceOccurrenceCollar (base : MapCode) (word : List (Fin base.dartCount)) where
  map : MapCode
  plane : map.IsPlanar
  old : Fin base.dartCount ↪ Fin map.dartCount
  slot : Fin base.dartCount → Bool → Fin map.dartCount
  count : map.dartCount = base.dartCount + 2 * word.length
  oldIndex : ∀ d, (old d).val = d.val
  slotIndex : ∀ d ∈ word, ∀ flag, (slot d flag).val = base.dartCount + 2 * word.idxOf d + flag.toNat
  oldPair : ∀ d, map.pairing (old d) = old (base.pairing d)
  slotPair : ∀ d ∈ word, ∀ flag, map.pairing (slot d flag) = slot d (!flag)
  tipFixed : ∀ d ∈ word, map.rotation (slot d true) = slot d true
  markedStep : ∀ d ∈ word, map.faceRotation (old d) = slot d false ∧
    map.faceRotation (slot d false) = slot d true ∧
    map.faceRotation (slot d true) = old (base.faceRotation d)
  unmarkedStep : ∀ d ∉ word, map.faceRotation (old d) = old (base.faceRotation d)

namespace FaceOccurrenceCollar

variable {base : MapCode} {word : List (Fin base.dartCount)}

/-- Original darts and new slots have disjoint numeric ranges. -/
theorem slot_ne_old (collar : FaceOccurrenceCollar base word) {d : Fin base.dartCount}
    (marked : d ∈ word) (flag : Bool) (a : Fin base.dartCount) : collar.slot d flag ≠ collar.old a := by
  intro same
  have positions := congrArg Fin.val same
  rw [collar.slotIndex d marked flag,collar.oldIndex] at positions
  omega

/-- Different occurrence slots keep different marker darts, even
when their original corners belong to the same vertex. -/
theorem slot_injective (collar : FaceOccurrenceCollar base word) {d e : Fin base.dartCount}
    (left : d ∈ word) (right : e ∈ word) {p q : Bool}
    (eq : collar.slot d p = collar.slot e q) : d = e ∧ p = q := by
  have positions := congrArg Fin.val eq
  rw [collar.slotIndex d left p,collar.slotIndex e right q] at positions
  have pSmall : p.toNat < 2 := by cases p <;> decide
  have qSmall : q.toNat < 2 := by cases q <;> decide
  have index : word.idxOf d = word.idxOf e := by omega
  have flag : p.toNat = q.toNat := by omega
  exact ⟨(List.idxOf_inj left).mp index, by cases p <;> cases q <;> simp_all⟩

def newMarker (code : MapCode) (anchor : Fin code.dartCount) (flag : Bool) :
    Fin (code.attachMarkerLeaf anchor).dartCount :=
  if flag then code.markerLeafDart anchor else code.markerNearDart anchor

theorem newMarker_val (code : MapCode) (anchor : Fin code.dartCount) (flag : Bool) :
    (newMarker code anchor flag).val = code.dartCount + flag.toNat := by
  cases flag <;> rfl

/-- Add one fresh occurrence in the current face collar. Its
attachment is at the opposite dart of the old face step. -/
def appendStep (collar : FaceOccurrenceCollar base word)
    (d : Fin base.dartCount) (fresh : d ∉ word) (well : base.WellFormed) :
    FaceOccurrenceCollar base (word ++ [d]) := by
  let current := collar.map
  let anchor := collar.old (base.pairing d)
  let next := current.attachMarkerLeaf anchor
  let lift := current.markerOldDartEmbedding anchor
  let marker := newMarker current anchor
  let slots (a : Fin base.dartCount) (flag : Bool) : Fin next.dartCount :=
    if a = d then marker flag else lift (collar.slot a flag)
  have nearSlot : slots d false = current.markerNearDart anchor := by
    simp [slots,marker,newMarker]
  have tipSlot : slots d true = current.markerLeafDart anchor := by
    simp [slots,marker,newMarker]
  have anchorMate : current.pairing anchor = collar.old d := by
    dsimp only [anchor,current]
    rw [collar.oldPair,well.2.1]
  have cornerNext : current.rotation anchor = collar.old (base.faceRotation d) := by
    have read := collar.unmarkedStep d fresh
    change current.rotation (current.pairing (collar.old d)) = _ at read
    rw [show current.pairing (collar.old d) = anchor from collar.oldPair d] at read
    exact read
  have atFresh (a : Fin base.dartCount) (different : a ≠ d) :
      next.faceRotation (lift (collar.old a)) = lift (current.faceRotation (collar.old a)) :=
    current.attachMarkerLeaf_faceRotation_oldOther collar.plane.1 anchor (collar.old a)
      (fun eq => different (collar.old.injective (eq.trans anchorMate)))
  have atMarker (a : Fin base.dartCount) (used : a ∈ word) (flag : Bool) :
      next.faceRotation (lift (collar.slot a flag)) = lift (current.faceRotation (collar.slot a flag)) :=
    current.attachMarkerLeaf_faceRotation_oldOther collar.plane.1 anchor (collar.slot a flag)
      (fun eq => collar.slot_ne_old used flag d (eq.trans anchorMate))
  have untouchedTip (a : Fin base.dartCount) (used : a ∈ word) :
      next.rotation (lift (collar.slot a true)) = lift (current.rotation (collar.slot a true)) :=
    current.attachMarkerLeaf_rotation_oldOther collar.plane.1 anchor (collar.slot a true)
      (collar.slot_ne_old used true (base.pairing d))
  refine
    { map := next
      plane := current.attachMarkerLeaf_isPlanar collar.plane anchor
      old := collar.old.trans lift
      slot := slots
      count := ?_
      oldIndex := fun a => collar.oldIndex a
      slotIndex := ?_
      oldPair := ?_
      slotPair := ?_
      tipFixed := ?_
      markedStep := ?_
      unmarkedStep := ?_ }
  · change current.dartCount + 2 = _
    rw [collar.count,List.length_append,List.length_singleton]
    omega
  · intro a used flag
    by_cases same : a = d
    · subst a
      have ind : (word ++ [d]).idxOf d = word.length := by
        rw [List.idxOf_append_of_notMem fresh]
        simp
      simp only [slots,ite_eq_left rfl,marker,newMarker_val,ind,current,collar.count]
    · have prior : a ∈ word := (List.mem_append.mp used).resolve_right (by simp [same])
      simp only [slots,ite_eq_right same,lift,MapCode.markerOldDartEmbedding_val,
        collar.slotIndex a prior flag,List.idxOf_append_of_mem prior]
  · intro a
    change next.pairing (lift (collar.old a)) = lift (collar.old (base.pairing a))
    rw [current.attachMarkerLeaf_pairing_old,collar.oldPair]
  · intro a used flag
    by_cases same : a = d
    · subst a
      cases flag
      · simpa only [Bool.not_false,nearSlot,tipSlot] using
          current.attachMarkerLeaf_pairing_near anchor
      · simpa only [Bool.not_true,nearSlot,tipSlot] using
          current.attachMarkerLeaf_pairing_leaf anchor
    · have prior : a ∈ word := (List.mem_append.mp used).resolve_right (by simp [same])
      simp only [slots,ite_eq_right same]
      rw [current.attachMarkerLeaf_pairing_old,collar.slotPair a prior flag]
  · intro a used
    by_cases same : a = d
    · subst a
      rw [tipSlot]
      exact current.attachMarkerLeaf_rotation_leaf anchor
    · have prior : a ∈ word := (List.mem_append.mp used).resolve_right (by simp [same])
      simp only [slots,ite_eq_right same]
      rw [untouchedTip a prior,collar.tipFixed a prior]
  · intro a used
    by_cases same : a = d
    · subst a
      rw [nearSlot,tipSlot]
      change next.faceRotation (lift (collar.old d)) = current.markerNearDart anchor ∧
        next.faceRotation (current.markerNearDart anchor) = current.markerLeafDart anchor ∧
        next.faceRotation (current.markerLeafDart anchor) = lift (collar.old (base.faceRotation d))
      refine ⟨?_,current.attachMarkerLeaf_faceRotation_near anchor,?_⟩
      · rw [← anchorMate]
        exact current.attachMarkerLeaf_faceRotation_anchorMate collar.plane.1 anchor
      · rw [current.attachMarkerLeaf_faceRotation_leaf,cornerNext]
    · have prior : a ∈ word := (List.mem_append.mp used).resolve_right (by simp [same])
      simp only [slots,ite_eq_right same]
      obtain ⟨near,tip,returns⟩ := collar.markedStep a prior
      exact ⟨(atFresh a same).trans (congrArg lift near),
        (atMarker a prior false).trans (congrArg lift tip),
        (atMarker a prior true).trans (congrArg lift returns)⟩
  · intro a absent
    have prior : a ∉ word := fun used => absent (List.mem_append_left _ used)
    have different : a ≠ d := fun same => absent (by simp [same])
    exact (atFresh a different).trans (congrArg lift (collar.unmarkedStep a prior))

end FaceOccurrenceCollar
end SymPlGH.Record
