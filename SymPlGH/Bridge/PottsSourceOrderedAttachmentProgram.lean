module

public import SymPlGH.Bridge.PottsSourceOrderedArityProgram
public import SymPlGH.Source.Map.MapCanonicalOrbitAttachment
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid vertex attachment codes

For each dart, the closed shape's attachment is twice its ordered
vertex number. Its canonical orbit minimum identifies that vertex;
the first index of the minimum in the distinct root row is therefore
the numeric vertex number. Every scan is paid for by framed source
tables, including the full list of dart identifiers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_pottsSourceOrderedAttachmentProgram := natBitEncoding
abbrev NL_pottsSourceOrderedAttachmentProgram := listBitEncoding N_pottsSourceOrderedAttachmentProgram

/-- The polynomial-time program sending `(roots, identifier)` to `2 * roots.idxOf identifier`. -/
noncomputable def numericOrderedAttachmentCode :
    Program (List ℕ × ℕ) ℕ (prodBitEncoding NL_pottsSourceOrderedAttachmentProgram N_pottsSourceOrderedAttachmentProgram) N_pottsSourceOrderedAttachmentProgram := by
  let targetFirst : Program (List ℕ × ℕ) (ℕ × List ℕ)
      (prodBitEncoding NL_pottsSourceOrderedAttachmentProgram N_pottsSourceOrderedAttachmentProgram) (prodBitEncoding N_pottsSourceOrderedAttachmentProgram NL_pottsSourceOrderedAttachmentProgram) :=
    swapProduct NL_pottsSourceOrderedAttachmentProgram N_pottsSourceOrderedAttachmentProgram
  let index : Program (List ℕ × ℕ) ℕ
      (prodBitEncoding NL_pottsSourceOrderedAttachmentProgram N_pottsSourceOrderedAttachmentProgram) N_pottsSourceOrderedAttachmentProgram :=
    (firstIndexFramedList N_pottsSourceOrderedAttachmentProgram).comp targetFirst
  exact add.comp (index.fanout index)

/-- The ordered attachment program computes the attachment code. -/
@[simp] theorem numericOrderedAttachmentCode_run
    (roots : List ℕ) (identifier : ℕ) :
    numericOrderedAttachmentCode.run (roots, identifier) =
      2 * roots.idxOf identifier := by
  simp [numericOrderedAttachmentCode, add_run]
  omega

/-- The program listing the vertex identifiers of a Potts input. -/
noncomputable def pottsSourceAllVertexIdentifiersProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL_pottsSourceOrderedAttachmentProgram :=
  numericVertexAllIdentifiers.comp
    ((projectFirst NL_pottsSourceOrderedAttachmentProgram NL_pottsSourceOrderedAttachmentProgram).comp pottsBitizedSourceTablesProgram)

/-- The vertex identifiers program lists the vertex of every dart. -/
theorem pottsSourceAllVertexIdentifiersProgram_correct
    (input : PlanarPottsInput) :
    pottsSourceAllVertexIdentifiersProgram.run input =
      List.ofFn (fun dart : Fin input.val.dartCount =>
        (SymPlGH.Algorithm.Pfaffian.permutationOrbitId
          input.val.rotation dart).val) := by
  change numericVertexAllIdentifiers.run
    (numericSuccessorTable input.val.rotation) = _
  exact numericVertexAllIdentifiers_mapCode input.val

/-- The program listing the ordered attachment codes of a Potts input. -/
noncomputable def pottsSourceOrderedAttachmentProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL_pottsSourceOrderedAttachmentProgram :=
  (retainedWordRow numericOrderedAttachmentCode).comp
    (pottsSourceVertexRepresentativesProgram.fanout
      pottsSourceAllVertexIdentifiersProgram)

/-- The attachment program computes the attachment of every dart. -/
theorem pottsSourceOrderedAttachmentProgram_run
    (input : PlanarPottsInput) :
    pottsSourceOrderedAttachmentProgram.run input =
      (pottsSourceAllVertexIdentifiersProgram.run input).map
        (fun identifier =>
          2 * (pottsSourceVertexRepresentativesProgram.run input).idxOf
            identifier) := by
  simp [pottsSourceOrderedAttachmentProgram]

/-- The ordered attachment program on a Potts input gives its raw shape. -/
theorem pottsSourceOrderedAttachmentProgram_rawShape
    (input : PlanarPottsInput) :
    pottsSourceOrderedAttachmentProgram.run input =
      (SymPlGH.Diagram.RawShapeCode.ofShapeCode
        (pottsSourceOrderedPresentation input).toShapeCode).attach := by
  rw [pottsSourceOrderedAttachmentProgram_run,
    pottsSourceAllVertexIdentifiersProgram_correct,
    pottsSourceVertexRepresentativesProgram_certificate]
  simp only [SymPlGH.Diagram.RawShapeCode.ofShapeCode,
    List.map_ofFn, Function.comp_def]
  congr 1
  funext dart
  have hrotation : input.val.rotation =
      (input.val.rotationPermutation input.property.1 :
        Fin input.val.dartCount → Fin input.val.dartCount) :=
    funext (input.val.rotationPermutation_apply input.property.1)
  rw [hrotation,
    idxOf_map_injective _ Fin.val_injective]
  exact (input.val.canonical_ordered_attachment_code input.property.1 dart).symm

end SymPlGH.Bridge
