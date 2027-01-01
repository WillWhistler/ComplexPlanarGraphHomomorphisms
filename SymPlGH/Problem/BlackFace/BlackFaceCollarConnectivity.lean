module

public import SymPlGH.Problem.BlackFace.BlackFaceOccurrenceCollar
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Source.Permutation.PermutationWalk

/-!
# Connectedness of the occurrence collar

Each new marker is connected to the original occurrence. The original
rotation paths remain paths after inserting marker detours. Counting
the explicit marker addresses accounts for every dart.
-/

@[expose] public section

namespace SymPlGH.Record.FaceOccurrenceCollar

open SymPlGH.Source SymPlGH.Source.Permutation

variable {base : MapCode} {word : List (Fin base.dartCount)}
variable (collar : FaceOccurrenceCollar base word)

private theorem face_path (dart : Fin collar.map.dartCount) :
    Relation.EqvGen collar.map.ComponentStep dart (collar.map.faceRotation dart) :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ (Or.inr rfl))
    (Relation.EqvGen.rel _ _ (Or.inl rfl))

private theorem facePath_eq (src dst : Fin collar.map.dartCount) (successor : collar.map.faceRotation src = dst) :
    Relation.EqvGen collar.map.ComponentStep src dst := by
  rw [← successor]
  exact collar.face_path src

private theorem old_face_path (dart : Fin base.dartCount) :
    Relation.EqvGen collar.map.ComponentStep (collar.old dart)
      (collar.old (base.faceRotation dart)) := by
  classical
  by_cases marked : dart ∈ word
  · obtain ⟨first,second,last⟩ := collar.markedStep dart marked
    exact Relation.EqvGen.trans _ _ _ (collar.facePath_eq _ _ first)
      (Relation.EqvGen.trans _ _ _ (collar.facePath_eq _ _ second)
        (collar.facePath_eq _ _ last))
  · exact collar.facePath_eq _ _ (collar.unmarkedStep dart marked)

private theorem oldPath (well : base.WellFormed) (connected : base.Connected)
    (a b : Fin base.dartCount) :
    Relation.EqvGen collar.map.ComponentStep (collar.old a) (collar.old b) := by
  apply eqvGen_map_of_rel collar.old ?_
    ((base.mem_reachableFrom_iff_eqvGen well a b).mp (connected a b))
  intro src dst step
  rcases step with rot | pair
  · have near := Relation.EqvGen.rel (r := collar.map.ComponentStep)
      (collar.old src) (collar.old (base.pairing src)) (Or.inr (collar.oldPair src))
    have iter := collar.old_face_path (base.pairing src)
    have equal : base.faceRotation (base.pairing src) = dst := by
      change base.rotation (base.pairing (base.pairing src)) = dst
      rw [well.2.1,rot]
    rw [equal] at iter
    exact Relation.EqvGen.trans _ _ _ near iter
  · exact Relation.EqvGen.rel _ _ (Or.inr ((collar.oldPair src).trans (congrArg collar.old pair)))

private theorem marker_path {dart : Fin base.dartCount} (marked : dart ∈ word) (flag : Bool) :
    Relation.EqvGen collar.map.ComponentStep (collar.old dart) (collar.slot dart flag) := by
  have first := collar.facePath_eq (collar.old dart) _ (collar.markedStep dart marked).1
  cases flag
  · exact first
  · exact Relation.EqvGen.trans _ _ _ first
      (collar.facePath_eq (collar.slot dart false) _ (collar.markedStep dart marked).2.1)

private theorem dart_exists_old (distinct : word.Nodup)
    (dart : Fin collar.map.dartCount) :
    ∃ old : Fin base.dartCount, Relation.EqvGen collar.map.ComponentStep (collar.old old) dart := by
  classical
  by_cases low : dart.val < base.dartCount
  · let old : Fin base.dartCount := ⟨dart.val,low⟩
    have same : collar.old old = dart := Fin.ext (collar.oldIndex old)
    exact ⟨old,same ▸ Relation.EqvGen.refl _⟩
  · let offset := dart.val - base.dartCount
    have lengthMatch : offset < 2*word.length := by
      have inside := dart.isLt.trans_le collar.count.le
      dsimp only [offset]
      omega
    have atIndex : offset/2 < word.length := by omega
    let old := word[offset/2]
    have marked : old ∈ word := List.getElem_mem atIndex
    let flag := (offset % 2 = 1 : Bool)
    have bit : flag.toNat = offset % 2 := by
      by_cases h : offset % 2 = 1
      · simp [flag,h]
      · have hzero : offset % 2 = 0 := by omega
        simp [flag,hzero]
    have same : collar.slot old flag = dart := by
      apply Fin.ext
      rw [collar.slotIndex old marked flag]
      change base.dartCount+2*word.idxOf word[offset/2]+flag.toNat = dart.val
      rw [distinct.idxOf_getElem _ atIndex,bit]
      dsimp only [offset]
      omega
    exact ⟨old,same ▸ collar.marker_path marked flag⟩

/-- An occurrence collar of a connected map is itself connected. -/
theorem connected (well : base.WellFormed) (baseConnected : base.Connected)
    (distinct : word.Nodup) : collar.map.Connected := by
  intro x y
  apply (collar.map.mem_reachableFrom_iff_eqvGen collar.plane.1 x y).2
  obtain ⟨a,first⟩ := collar.dart_exists_old distinct x
  obtain ⟨b,last⟩ := collar.dart_exists_old distinct y
  exact Relation.EqvGen.trans _ _ _ first.symm
    (Relation.EqvGen.trans _ _ _ (collar.oldPath well baseConnected a b) last)

end SymPlGH.Record.FaceOccurrenceCollar
