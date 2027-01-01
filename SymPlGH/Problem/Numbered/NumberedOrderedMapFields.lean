module

public import SymPlGH.Problem.BlackFace.BlackFaceNumberedCollarProgram
public import SymPlGH.Bridge.PottsSourceOrderedAttachmentProgram
public import SymPlGH.Bridge.PottsNumericOrderedPortRowSemantics

/-!
# Canonical ordered shape fields from a numbered rotation table

Closed shape labels use the least dart of each vertex orbit. The
canonical port rows start at that dart and follow inverse rotation.
The numeric port and attachment scanners work directly on
the original rotation table, including for disconnected maps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Diagram
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured

abbrev N_numberedOrderedMapFields := natBitEncoding
abbrev Row_numberedOrderedMapFields := listBitEncoding N_numberedOrderedMapFields
abbrev Rows_numberedOrderedMapFields := listBitEncoding Row_numberedOrderedMapFields

/-- The machine's vertex seeds are the canonical ordered-shape seeds. -/
theorem numberedMapVertexSeeds_exact (code : MapCode) (well : code.WellFormed) :
    numericVertexRepresentatives.run (numericSuccessorTable code.rotation) =
      (canonicalOrbitSeeds (code.rotationPermutation well)).map Fin.val := by
  rw [numericVertexRepresentatives_mapCode]
  simp only [canonicalOrbitSeeds,Fin.ext_iff]
  rfl

/-- Print the ordered port rows of every vertex of the numbered map. -/
def numberedMapPortRowsProgram : Program (List ℕ) (List (List ℕ)) Row_numberedOrderedMapFields Rows_numberedOrderedMapFields :=
  (retainedWordRow numericOrderedPortRow).comp
    (numericInverseRotationTable.fanout numericVertexRepresentatives)

/-- The printed rows are the actual presentation rows, in literal dart
numbers and cyclic port order. -/
theorem numberedMapPortRowsProgram_exact (code : MapCode) (well : code.WellFormed) :
    numberedMapPortRowsProgram.run (numericSuccessorTable code.rotation) =
      (code.canonicalOrderedRowsCertificate well).rows.map (List.map Fin.val) := by
  simp only [numberedMapPortRowsProgram,Program.comp_run,Program.fanout_run,retainedWordRow_run,
    numericInverseRotation_exact code well,numberedMapVertexSeeds_exact code well,
    MapCode.canonicalOrderedRowsCertificate,canonicalOrbitRows,List.map_map]
  apply List.map_congr_left
  intro seed _
  exact numericOrderedPortRow_permutation (code.rotationPermutation well).symm seed

/-- Print the vertex number of every numbered dart as an internal
attachment field of the raw shape. -/
def numberedMapAttachmentProgram : Program (List ℕ) (List ℕ) Row_numberedOrderedMapFields Row_numberedOrderedMapFields :=
  (retainedWordRow numericOrderedAttachmentCode).comp
    (numericVertexRepresentatives.fanout numericVertexAllIdentifiers)

/-- On the successor table of the rotation of a well-formed map code, the attachment program
    returns the attachment of the canonical ordered rows shape code. -/
theorem numberedMapAttachmentProgram_exact (code : MapCode) (well : code.WellFormed) :
    numberedMapAttachmentProgram.run (numericSuccessorTable code.rotation) =
      (RawShapeCode.ofShapeCode (code.canonicalOrderedRowsCertificate well).toPresentation.toShapeCode).attach := by
  simp only [numberedMapAttachmentProgram,Program.comp_run,Program.fanout_run,retainedWordRow_run,
    numericVertexAllIdentifiers_mapCode,numberedMapVertexSeeds_exact code well,RawShapeCode.ofShapeCode,List.map_ofFn]
  apply congrArg List.ofFn
  funext dart
  rw [Function.comp_apply,numericOrderedAttachmentCode_run,
    show permutationOrbitId code.rotation dart = permutationOrbitId (code.rotationPermutation well) dart from rfl,
    idxOf_map_injective _ Fin.val_injective]
  exact (code.canonical_ordered_attachment_code well dart).symm

end SymPlGH.Record
