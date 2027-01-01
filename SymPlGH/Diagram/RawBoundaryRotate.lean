module

public import SymPlGH.Diagram.RawEncoding
public import SymPlGH.Source.BoundaryRotation
public import SymPlGH.Diagram.Encoding

/-!
# Total raw cyclic boundary rotation

The unchecked operation increments each in-range boundary attachment index
modulo the declared boundary count and retains out-of-range tags. Its boundary
flag row moves the final entry to the front, using the row's actual length
even on malformed records. Serialization of a typed shape commutes exactly
with this operation.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

/-- Increment a valid boundary position cyclically and retain malformed
out-of-range positions. -/
def rotateBoundaryIndex (boundaryCount boundary : ℕ) : ℕ :=
  if boundary < boundaryCount then
    (boundary + 1) % boundaryCount
  else boundary

/-- The boundary rotation index is a cyclic rotation. -/
theorem rotateBoundaryIndex_eq_finRotate
    {boundaryCount boundary : ℕ}
    (hboundary : boundary < boundaryCount) :
    rotateBoundaryIndex boundaryCount boundary =
      (finRotate boundaryCount (⟨boundary, hboundary⟩ : Fin boundaryCount)).val := by
  simp only [rotateBoundaryIndex, ite_eq_left hboundary, finRotate_apply]
  simp [Fin.val_add]

/-- The rotated boundary index stays below the boundary count. -/
theorem rotateBoundaryIndex_lt
    {boundaryCount boundary : ℕ}
    (hboundary : boundary < boundaryCount) :
    rotateBoundaryIndex boundaryCount boundary < boundaryCount := by
  simp only [rotateBoundaryIndex, ite_eq_left hboundary]
  exact Nat.mod_lt _ (Nat.zero_lt_of_lt hboundary)

/-- Rotate an odd boundary attachment tag; even vertex tags are unchanged. -/
def rotateBoundaryAttachment (boundaryCount entry : ℕ) : ℕ :=
  if entry % 2 = 1 then
    2 * rotateBoundaryIndex boundaryCount (entry / 2) + 1
  else entry

/-- The complete boundary-flag row in the new cyclic order. -/
def rotateBoundaryFlagRow {α : Type} (row : List α) : List α :=
  List.ofFn fun index : Fin row.length =>
    row.get ((finRotate row.length).symm index)

/-- Rotating a boundary row keeps its length. -/
@[simp]
theorem rotateBoundaryFlagRow_length {α : Type} (row : List α) :
    (rotateBoundaryFlagRow row).length = row.length := by
  simp [rotateBoundaryFlagRow]

/-- Every entry of the rotated boundary flag row is an entry of the original row. -/
theorem mem_of_rotateBoundaryFlagRow
    {α : Type} {row : List α} {entry : α}
    (hentry : entry ∈ rotateBoundaryFlagRow row) :
    entry ∈ row := by
  unfold rotateBoundaryFlagRow at hentry
  rcases (List.mem_ofFn' _ _).mp hentry with ⟨index, rfl⟩
  exact List.mem_iff_get.mpr ⟨(finRotate row.length).symm index, rfl⟩

private theorem cast_rotate_symm_cast
    {a b : ℕ} (h : a = b) (h' : b = a) (index : Fin a) :
    Fin.cast h' ((finRotate b).symm (Fin.cast h index)) =
      (finRotate a).symm index := by
  cases h
  rfl

private theorem get_map
    {α β : Type} (f : α → β) (row : List α)
    (index : Fin (row.map f).length) :
    (row.map f).get index =
      f (row.get (Fin.cast (List.length_map f) index)) := by
  change (row.map f)[index.val] =
    f (row[(Fin.cast (List.length_map f) index).val])
  simp

/-- Cyclically shift every boundary position in an unchecked raw shape. -/
def rotateBoundary (code : RawShapeCode) : RawShapeCode where
  flag_count := code.flag_count
  vertexCount := code.vertexCount
  boundaryCount := code.boundaryCount
  attach := code.attach.map (rotateBoundaryAttachment code.boundaryCount)
  pairing := code.pairing
  arity := code.arity
  portFlag := code.portFlag
  boundaryFlag := rotateBoundaryFlagRow code.boundaryFlag
  circles := code.circles

/-- Rotating the boundary keeps the item count. -/
@[simp]
theorem rotateBoundary_itemCount (code : RawShapeCode) :
    code.rotateBoundary.itemCount = code.itemCount := by
  simp [itemCount, rotateBoundary]

/-- Rotating the boundary keeps the serialised length. -/
@[simp]
theorem rotateBoundary_serialise_length (code : RawShapeCode) :
    code.rotateBoundary.serialise.length = code.serialise.length := by
  simp [serialise, rotateBoundary]

/-- Rotating an attachment code rotates the attachment. -/
theorem rotateBoundaryAttachment_attachmentCode
    {vertexCount boundaryCount : ℕ}
    (attachment : Fin vertexCount ⊕ Fin boundaryCount) :
    rotateBoundaryAttachment boundaryCount
        (attachmentCode attachment) =
      attachmentCode
        (attachment.map id (finRotate boundaryCount)) := by
  cases attachment with
  | inl vertex =>
      simp [attachmentCode, rotateBoundaryAttachment]
  | inr boundary =>
      change
        (if (2 * boundary.val + 1) % 2 = 1 then
            2 * rotateBoundaryIndex boundaryCount
              ((2 * boundary.val + 1) / 2) + 1
          else
            2 * boundary.val + 1) =
          2 * (finRotate boundaryCount boundary).val + 1
      rw [ite_eq_left (by omega)]
      have hquotient :
          (2 * boundary.val + 1) / 2 = boundary.val := by omega
      rw [hquotient, rotateBoundaryIndex_eq_finRotate boundary.isLt]

/-- Rotating a row read from a function reads it at the rotated index. -/
theorem rotateBoundaryFlagRow_ofFn
    {α : Type} {n : ℕ} (row : Fin n → α) :
    rotateBoundaryFlagRow (List.ofFn row) =
      List.ofFn (fun index => row ((finRotate n).symm index)) := by
  unfold rotateBoundaryFlagRow
  simp only [List.length_ofFn]
  congr 1
  funext index
  simp only [List.get_ofFn]
  exact congrArg row
    (cast_rotate_symm_cast
      (show n = (List.ofFn row).length by simp)
      (show (List.ofFn row).length = n by simp) index)

/-- Rotating a row commutes with mapping. -/
theorem rotateBoundaryFlagRow_map
    {α β : Type} (f : α → β) (row : List α) :
    rotateBoundaryFlagRow (row.map f) =
      (rotateBoundaryFlagRow row).map f := by
  unfold rotateBoundaryFlagRow
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp only [List.getElem_ofFn, get_map]
    simp only [List.getElem_map, List.getElem_ofFn]
    apply congrArg f
    apply congrArg row.get
    exact cast_rotate_symm_cast
      (show row.length = (row.map f).length by simp)
      (List.length_map f)
      (⟨index, by simpa using hright⟩ : Fin row.length)

/-- The last flag moves to the front under one cyclic rotation. -/
theorem rotateBoundaryFlagRow_append_singleton
    {α : Type} (initial : List α) (last : α) :
    rotateBoundaryFlagRow (initial ++ [last]) =
      last :: initial := by
  have hsnoc :
      List.ofFn (@Fin.snoc _ (fun _ => α) initial.get last) =
        initial ++ [last] := by
    rw [List.ofFn_succ']
    simp [Fin.snoc_castSucc, Fin.snoc_last,
      List.concat_eq_append]
  rw [← hsnoc, rotateBoundaryFlagRow_ofFn]
  have hfunction :
      (fun index : Fin (initial.length + 1) =>
        @Fin.snoc _ (fun _ => α) initial.get last
          ((finRotate (initial.length + 1)).symm index)) =
        @Fin.cons _ (fun _ => α) last initial.get := by
    funext index
    have h := congrFun
      (Fin.snoc_eq_cons_rotate initial.get last)
      ((finRotate (initial.length + 1)).symm index)
    simpa using h
  rw [hfunction, List.ofFn_cons]
  simp

/-- A list implementation of the cyclic flag-row operation using reverse,
first-element selection, erasure, and reverse again. -/
theorem rotateBoundaryFlagRow_eq_selectErase
    (row : List ℕ) :
    rotateBoundaryFlagRow row =
      if 0 < row.length then
        [(row.reverse[0]?).getD 0] ++
          (row.reverse.eraseIdx 0).reverse
      else [] := by
  cases hreverse : row.reverse with
  | nil =>
      have hrow : row = [] := by
        have h := congrArg List.reverse hreverse
        simpa using h
      subst row
      simp [rotateBoundaryFlagRow]
  | cons last rest =>
      have hrow : row = rest.reverse ++ [last] := by
        have h := congrArg List.reverse hreverse
        simpa using h
      rw [hrow, rotateBoundaryFlagRow_append_singleton]
      simp

/-- Serialization commutes exactly with cyclic boundary rotation. -/
theorem ofShapeCode_rotateBoundary (code : ShapeCode) :
    ofShapeCode code.rotateBoundary =
      (ofShapeCode code).rotateBoundary := by
  unfold ofShapeCode
  unfold ShapeCode.rotateBoundary ShapeCode.relabelBoundary
    RawShapeCode.rotateBoundary
  congr 1
  · dsimp only
    simp only [List.map_ofFn]
    apply congrArg List.ofFn
    funext flag
    exact (rotateBoundaryAttachment_attachmentCode (code.attach flag)).symm
  · dsimp only
    rw [rotateBoundaryFlagRow_map,
      rotateBoundaryFlagRow_ofFn]

end SymPlGH.Diagram.RawShapeCode
