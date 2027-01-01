module

public import SymPlGH.Source.Map.MapMarkerLeafAttachment
public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbedding
public import SymPlGH.Source.Map.MapPermutations

/-!
# A marker leaf extends one face at a specified corner

Adding the pendant edge keeps the old pairs and inserts two fresh
darts into one face walk. The first return of the enlarged face
permutation on the original darts is the old face permutation.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation

/-- The original darts viewed in the carrier of one selected
attachment. -/
def markerOldDartEmbedding (code : MapCode) (anchor : Fin code.dartCount) :
    Fin code.dartCount ↪ Fin (code.attachMarkerLeaf anchor).dartCount where
  toFun := fun old => code.markerOldDart old
  inj' := by
    intro first second equal
    exact Sum.inl.inj (finSumFinEquiv.injective equal)

/-- Old darts keep their numbers after attaching a marker leaf. -/
@[simp] theorem markerOldDartEmbedding_val (code : MapCode)
    (anchor old : Fin code.dartCount) : (code.markerOldDartEmbedding anchor old).val = old.val := rfl

/-- Adding the edge preserves every old paired incidence. -/
theorem attachMarkerLeaf_pairing_old (code : MapCode) (anchor old : Fin code.dartCount) :
    (code.attachMarkerLeaf anchor).pairing (code.markerOldDartEmbedding anchor old) =
      code.markerOldDartEmbedding anchor (code.pairing old) := by
  exact code.disjointSum_pairing_left markerEdgeMap old

/-- Only the face step from the opposite dart of the selected incidence
is changed. -/
theorem attachMarkerLeaf_faceRotation_oldOther (code : MapCode) (well : code.WellFormed)
    (anchor old : Fin code.dartCount) (different : old ≠ code.pairing anchor) :
    (code.attachMarkerLeaf anchor).faceRotation (code.markerOldDartEmbedding anchor old) =
      code.markerOldDartEmbedding anchor (code.faceRotation old) := by
  have mateDifferent : code.pairing old ≠ anchor := by
    intro equal
    apply different
    rw [← equal, well.2.1 old]
  unfold faceRotation
  rw [attachMarkerLeaf_pairing_old]
  exact code.attachMarkerLeaf_rotation_oldOther well anchor (code.pairing old) mateDifferent

/-- After attaching a marker leaf, the face rotation sends the anchor's mate to the near dart. -/
theorem attachMarkerLeaf_faceRotation_anchorMate (code : MapCode) (well : code.WellFormed)
    (anchor : Fin code.dartCount) :
    (code.attachMarkerLeaf anchor).faceRotation (code.markerOldDartEmbedding anchor (code.pairing anchor)) =
      code.markerNearDart anchor := by
  unfold faceRotation
  rw [attachMarkerLeaf_pairing_old, well.2.1 anchor]
  exact code.attachMarkerLeaf_rotation_oldAnchor anchor

/-- After attaching a marker leaf, the face rotation sends the near dart to the leaf dart. -/
theorem attachMarkerLeaf_faceRotation_near (code : MapCode) (anchor : Fin code.dartCount) :
    (code.attachMarkerLeaf anchor).faceRotation (code.markerNearDart anchor) =
      code.markerLeafDart anchor := by
  unfold faceRotation
  rw [attachMarkerLeaf_pairing_near]
  exact code.attachMarkerLeaf_rotation_leaf anchor

/-- After attaching a marker leaf, the face rotation sends the leaf dart to the rotation of the
    anchor. -/
theorem attachMarkerLeaf_faceRotation_leaf (code : MapCode) (anchor : Fin code.dartCount) :
    (code.attachMarkerLeaf anchor).faceRotation (code.markerLeafDart anchor) =
      code.markerOldDartEmbedding anchor (code.rotation anchor) := by
  unfold faceRotation
  rw [attachMarkerLeaf_pairing_leaf]
  exact code.attachMarkerLeaf_rotation_near anchor

end SymPlGH.Source.MapCode
