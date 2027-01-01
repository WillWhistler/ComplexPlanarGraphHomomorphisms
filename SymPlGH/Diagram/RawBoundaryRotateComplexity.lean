module

public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Diagram.RawBoundaryRotate

/-!
# Standard-machine arithmetic for cyclic boundary rotation

The guarded index operation is assembled from binary comparison, successor,
division with remainder, and Boolean selection. The parity-tagged attachment
operation adds canonical division by two and odd-tag reconstruction. The
retained-row host then maps this operation over an arbitrarily long attachment
table while sharing the declared boundary count.

The flag-row program reverses the list, selects and erases the first entry,
then reverses the remainder and prepends the selected value. It chooses the
empty output for an empty input. The complete record assembly is in
`RawBoundaryRotateRecordProgram`.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Guarded one-step cyclic shift of a boundary index, including the
out-of-range identity branch, by an explicit standard polynomial-time TM2. -/
noncomputable def boundaryIndexRotateProgram :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding := by
  let boundaryCount := projectFirst natBitEncoding natBitEncoding
  let boundary := projectSecond natBitEncoding natBitEncoding
  let inRange := lessThan.comp (boundary.fanout boundaryCount)
  let incremented := successor.comp boundary
  let remainder :=
    (projectSecond natBitEncoding natBitEncoding).comp
      (naturalDivMod.comp
        (incremented.fanout boundaryCount))
  exact
    ((selectByBool natBitEncoding).comp
      (inRange.fanout (remainder.fanout boundary))).transport
        (fun input => rotateBoundaryIndex input.1 input.2)
        (by
          rintro ⟨count, index⟩
          simp [boundaryCount, boundary, inRange,
            incremented, remainder, rotateBoundaryIndex])

/-- `boundaryIndexRotateProgram` computes `rotateBoundaryIndex`. -/
@[simp]
theorem boundaryIndexRotateProgram_run
    (boundaryCount boundary : ℕ) :
    boundaryIndexRotateProgram.run
        (boundaryCount, boundary) =
      rotateBoundaryIndex boundaryCount boundary :=
  rfl

/-- One complete even/odd attachment transformation, preserving malformed
out-of-range labels as specified by the total raw operation. -/
noncomputable def boundaryAttachmentRotateProgram :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding := by
  let boundaryCount := projectFirst natBitEncoding natBitEncoding
  let entry := projectSecond natBitEncoding natBitEncoding
  let odd := parity.comp entry
  let index := divTwo.comp entry
  let rotated := boundaryIndexRotateProgram.comp
    (boundaryCount.fanout index)
  let retagged := twoMulAddOne.comp rotated
  exact
    ((selectByBool natBitEncoding).comp
      (odd.fanout (retagged.fanout entry))).transport
        (fun input => rotateBoundaryAttachment input.1 input.2)
        (by
          rintro ⟨count, value⟩
          simp [boundaryCount, entry, odd, index, rotated,
            retagged, rotateBoundaryAttachment])

/-- `boundaryAttachmentRotateProgram` computes `rotateBoundaryAttachment`. -/
@[simp]
theorem boundaryAttachmentRotateProgram_run
    (boundaryCount entry : ℕ) :
    boundaryAttachmentRotateProgram.run
        (boundaryCount, entry) =
      rotateBoundaryAttachment boundaryCount entry :=
  rfl

/-- Share the boundary count across the entire attachment row. -/
noncomputable def attachmentRowRotateProgram :
    Program (ℕ × List ℕ) (List ℕ)
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding))
      (listBitEncoding natBitEncoding) :=
  (retainedWordRow boundaryAttachmentRotateProgram).transport
    (fun input =>
      input.2.map (rotateBoundaryAttachment input.1))
    (by rintro ⟨count, entries⟩; rfl)

/-- The attachment rotation program rotates each attachment. -/
@[simp]
theorem attachmentRowRotateProgram_run
    (boundaryCount : ℕ) (entries : List ℕ) :
    attachmentRowRotateProgram.run
        (boundaryCount, entries) =
      entries.map (rotateBoundaryAttachment boundaryCount) :=
  rfl

/-- Cyclically move the last boundary-flag entry to the front using framed
list primitives. The semantic theorem includes the empty-row case. -/
noncomputable def boundaryFlagRotateProgram :
    Program (List ℕ) (List ℕ)
      (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding) := by
  let rowEncoding := listBitEncoding natBitEncoding
  let reversed := reverseFramedList natBitEncoding
  let zero := constant rowEncoding natBitEncoding 0
  let selected :=
    (selectEraseFramedList natBitEncoding).comp
      (zero.fanout reversed)
  let picked :=
    (optionGetD natBitEncoding 0).comp
      ((projectFirst
        (optionBitEncoding natBitEncoding)
        rowEncoding).comp selected)
  let remaining :=
    reversed.comp
      ((projectSecond
        (optionBitEncoding natBitEncoding)
        rowEncoding).comp selected)
  let candidate :=
    (appendFramedList natBitEncoding).comp
      (((singletonFramedList natBitEncoding).comp picked).fanout
        remaining)
  let nonempty :=
    lessThan.comp
      (zero.fanout (lengthFramedList natBitEncoding))
  let empty := constant rowEncoding rowEncoding ([] : List ℕ)
  exact
    ((selectByBool rowEncoding).comp
      (nonempty.fanout (candidate.fanout empty))).transport
        rotateBoundaryFlagRow
        (by
          intro row
          rw [rotateBoundaryFlagRow_eq_selectErase]
          simp [rowEncoding, reversed, zero, selected,
            picked, remaining, candidate, nonempty, empty])

/-- `boundaryFlagRotateProgram` computes `rotateBoundaryFlagRow`. -/
@[simp]
theorem boundaryFlagRotateProgram_run
    (row : List ℕ) :
    boundaryFlagRotateProgram.run row =
      rotateBoundaryFlagRow row :=
  rfl

end SymPlGH.Diagram.RawShapeCode
