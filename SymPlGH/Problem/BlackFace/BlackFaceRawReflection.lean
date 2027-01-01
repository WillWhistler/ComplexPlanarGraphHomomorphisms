module

public import SymPlGH.Problem.BlackFace.BlackFacePatchInsertion
public import SymPlGH.Diagram.RawGlueMachineFields
public import SymPlGH.Diagram.RawGlueMachineAssembly
public import SymPlGH.Diagram.RawBoundaryReverseCorrectness
public import SymPlGH.Diagram.RawBoundaryReverseComplexity

/-!
# Costed reflection of a raw shape

The machine reverses both the internal port rows and the boundary row.
Its pairing and vertex numbering remain literal. The two kinds of
reversal together give the reflected patch used in face substitution.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev BlackFaceRawReflection.N := natBitEncoding
open BlackFaceRawReflection
abbrev BlackFaceRawReflection.Row := listBitEncoding N
abbrev BlackFaceRawReflection.Rows := listBitEncoding Row
abbrev BlackFaceRawReflection.Raw := RawShapeCode.bitEncoding

/-- Reflect the literal ordered raw rows. -/
def reflectedRawShape (code : RawShapeCode) : RawShapeCode :=
  { code.reverseBoundary with portFlag := code.portFlag.map List.reverse }

def rawReflectionRows : Program RawShapeCode (List (List ℕ)) Raw Rows := by
  let keep := RawShapeCode.fixedNaturalRowProgram
  let attach := RawShapeCode.attachmentRowReverseProgram.comp ((RawShapeCode.scalarNaturalProgram 2).fanout (keep 4))
  let boundary := RawShapeCode.boundaryFlagReverseProgram.comp (keep 7)
  let ports := (mapFramedList (reverseFramedList N)).comp RawShapeCode.naturalPortRowsProgram
  let prepend := RawShapeCode.prependNaturalFieldProgram (Input := RawShapeCode) (inputEncoding := Raw)
  exact prepend (keep 0) (prepend (keep 1) (prepend (keep 2) (prepend (keep 3)
    (prepend attach (prepend (keep 5) (prepend (keep 6) (prepend boundary ports)))))))

theorem rawReflectionRows_run (code : RawShapeCode) :
    rawReflectionRows.run code = (reflectedRawShape code).serialise := by
  simp only [rawReflectionRows,RawShapeCode.prependNaturalFieldProgram_run,Program.comp_run,Program.fanout_run,
    RawShapeCode.fixedNaturalRowProgram_run,RawShapeCode.scalarNaturalProgram_run,
    RawShapeCode.attachmentRowReverseProgram_run,RawShapeCode.boundaryFlagReverseProgram_run,
    mapFramedList_run,RawShapeCode.naturalPortRowsProgram_run,
    reflectedRawShape,RawShapeCode.reverseBoundary,RawShapeCode.serialise]
  rfl

/-- Print the complete reflected raw shape. -/
def reflectRawShapeProgram : Program RawShapeCode RawShapeCode Raw Raw where
  run := reflectedRawShape
  outputSize := PolynomialOutputSize.transport_encoding (inputMap := id) (function := reflectedRawShape)
    (fun _ => rfl) (fun code => by rw [rawReflectionRows_run]; rfl) rawReflectionRows.outputSize
  polytime := PolytimeComputable.transport_encoding (inputMap := id) (function := reflectedRawShape)
    (fun _ => rfl) (fun code => by rw [rawReflectionRows_run]; rfl) rawReflectionRows.polytime

private theorem reverse_row_of_fn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    rw [List.getElem_reverse]
    simp only [List.getElem_ofFn]
    apply congrArg f
    apply Fin.ext
    simp only [List.length_ofFn,Fin.rev]
    omega

private theorem raw_reverse_vertex_ports (shape : ShapeCode) :
    RawShapeCode.ofShapeCode shape.reverseVertexPorts =
      { RawShapeCode.ofShapeCode shape with portFlag := (RawShapeCode.ofShapeCode shape).portFlag.map List.reverse } := by
  unfold RawShapeCode.ofShapeCode ShapeCode.reverseVertexPorts
  congr 1
  simp only [List.map_ofFn]
  apply congrArg List.ofFn
  funext v
  exact (reverse_row_of_fn (fun i => (shape.portFlag v i).val)).symm

/-- The numbered reflection is exact for the canonical reflected shape. -/
theorem reflectRawShapeProgram_exact (shape : ShapeCode) :
    reflectRawShapeProgram.run (RawShapeCode.ofShapeCode shape) = RawShapeCode.ofShapeCode shape.reverseAllPorts := by
  change reflectedRawShape (RawShapeCode.ofShapeCode shape) = RawShapeCode.ofShapeCode shape.reverseVertexPorts.reverseBoundary
  rw [RawShapeCode.ofShapeCode_reverseBoundary,raw_reverse_vertex_ports]
  rfl

end SymPlGH.Record
