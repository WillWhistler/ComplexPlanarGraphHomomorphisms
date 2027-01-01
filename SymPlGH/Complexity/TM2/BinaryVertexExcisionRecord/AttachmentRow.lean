module

public import SymPlGH.Complexity.TM2.BinaryVertexExcisionRecord.AttachmentEntry
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Finite indexed attachment-row transformation

The retained context is parsed once, and the generic finite row host
generates one zero-based flag index per physical attachment frame.  It calls
the certified entry client, then emits the results in the original order.
The loop is bounded by the number of encoded frames, even for malformed
attachment words and out-of-range requested vertices.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryVertexExcisionRecord

open SymPlGH.Complexity.Structured

/-- Exact input encoding consumed by the indexed retained-row host. -/
abbrev attachmentRowInputEncoding :
    BitEncoding (AttachmentContext × List (List Bool)) :=
  TM2IndexedRetainedWordRow.inputEncoding
    attachmentContextEncoding bitstringEncoding

/-- Transform every attachment using its physical flag index. -/
def exciseAttachmentRow
    (input : AttachmentContext × List (List Bool)) :
    List (List Bool) :=
  input.2.mapIdx fun flag entry =>
    exciseAttachmentEntry (input.1, (flag, entry))

/-- Polynomial-time indexed row map obtained from the finite entry client. -/
noncomputable def exciseAttachmentRowProgram :
    Program
      (AttachmentContext × List (List Bool))
      (List (List Bool))
      attachmentRowInputEncoding portRowEncoding :=
  (indexedRetainedWordRow exciseAttachmentEntryProgram).transport
    exciseAttachmentRow
    (fun input => by
      rcases input with ⟨context, entries⟩
      exact indexedRetainedWordRow_run
        exciseAttachmentEntryProgram context entries)

/-- The program computes `exciseAttachmentRow`. -/
@[simp]
theorem exciseAttachmentRowProgram_run
    (input : AttachmentContext × List (List Bool)) :
    exciseAttachmentRowProgram.run input =
      exciseAttachmentRow input :=
  rfl

/-- The complete mapped row is precisely the raw-word excision attachment
field, including the literal odd-word preservation branch. -/
theorem exciseAttachmentRow_record
    (record : RecordWords) (removedVertex : List Bool) :
    exciseAttachmentRow
        ((record.boundaryCount,
          (removedVertex, record.vertexPortRow removedVertex)),
          record.attach) =
      (RecordWords.exciseVertex
        (record, removedVertex)).attach := by
  rfl

end SymPlGH.Complexity.TM2BinaryVertexExcisionRecord
