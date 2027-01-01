module

public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Diagram.RawBoundaryRotateComplexity

/-!
# Standard-machine program for the complete serialized rotation record

The raw shape encoding is a framed list of natural rows. Fixed-index list
selection reads the boundary count, attachment row, and boundary-flag row.
The rotation subprograms compute the two changed rows, and two
indexed list-set programs replace them. The arbitrary port-row suffix is
copied unchanged, including malformed or inconsistent table records.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev RawBoundaryRotateRecordProgram.rowEncoding : BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding
open RawBoundaryRotateRecordProgram

abbrev RawBoundaryRotateRecordProgram.rowsEncoding : BitEncoding (List (List ℕ)) :=
  listBitEncoding rowEncoding

/-- Read one physical row, with the empty row for an absent index. -/
noncomputable def selectSerialisedRow (field : ℕ) :
    Program (List (List ℕ)) (List ℕ)
      rowsEncoding rowEncoding :=
  ((selectFramedListGetD rowEncoding []).comp
    ((constant rowsEncoding natBitEncoding field).fanout
      (Program.identity rowsEncoding))).transport
        (fun rows => rows[field]?.getD [])
        (fun _ => rfl)

@[simp]
theorem selectSerialisedRow_run
    (field : ℕ) (rows : List (List ℕ)) :
    (selectSerialisedRow field).run rows =
      rows[field]?.getD [] :=
  rfl

/-- Read the natural payload of the singleton boundary-count row. -/
noncomputable def selectSerialisedBoundaryCount :
    Program (List (List ℕ)) ℕ
      rowsEncoding natBitEncoding :=
  ((selectFramedListGetD natBitEncoding 0).comp
    ((constant rowsEncoding natBitEncoding 0).fanout
      (selectSerialisedRow 2))).transport
        (fun rows => (rows[2]?.getD [])[0]?.getD 0)
        (fun _ => rfl)

@[simp]
theorem selectSerialisedBoundaryCount_run
    (rows : List (List ℕ)) :
    selectSerialisedBoundaryCount.run rows =
      (rows[2]?.getD [])[0]?.getD 0 :=
  rfl

/-- Transform the attachment and flag rows of an arbitrary framed-list
record, retaining all other rows exactly. -/
noncomputable def rotateSerialisedProgram :
    Program (List (List ℕ)) (List (List ℕ))
      rowsEncoding rowsEncoding := by
  let count := selectSerialisedBoundaryCount
  let attach := selectSerialisedRow 4
  let flags := selectSerialisedRow 7
  let newAttach :=
    attachmentRowRotateProgram.comp (count.fanout attach)
  let newFlags := boundaryFlagRotateProgram.comp flags
  let four := constant rowsEncoding natBitEncoding 4
  let seven := constant rowsEncoding natBitEncoding 7
  let setAttach :=
    (setFramedList rowEncoding).comp
      ((four.fanout newAttach).fanout
        (Program.identity rowsEncoding))
  exact
    (setFramedList rowEncoding).comp
      ((seven.fanout newFlags).fanout setAttach)

/-- The serialised rotation program rotates the attachment field. -/
@[simp]
theorem rotateSerialisedProgram_run
    (rows : List (List ℕ)) :
    rotateSerialisedProgram.run rows =
      (rows.set 4
        ((rows[4]?.getD []).map
          (rotateBoundaryAttachment
            ((rows[2]?.getD [])[0]?.getD 0)))).set 7
        (rotateBoundaryFlagRow (rows[7]?.getD [])) :=
  rfl

/-- The framed-list program computes exactly the raw record's complete
serialization, including its variable-length port-row suffix. -/
theorem rotateSerialisedProgram_serialise
    (code : RawShapeCode) :
    rotateSerialisedProgram.run code.serialise =
      code.rotateBoundary.serialise := by
  simp [rotateSerialisedProgram_run, serialise, rotateBoundary]

end SymPlGH.Diagram.RawShapeCode
