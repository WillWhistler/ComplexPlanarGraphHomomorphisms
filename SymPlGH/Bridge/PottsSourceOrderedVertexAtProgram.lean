module

public import SymPlGH.Bridge.PottsSourceOrderedAttachmentProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid ordered vertex lookup at a numbered dart

The TM2 prints the complete raw ordered attachment table.
A framed index scan selects one even attachment code, and binary
division by two reads its vertex number. This is the precise
machine-readable counterpart of a valid ordered presentation's
vertex origin at an actual numbered dart.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Source
open SymPlGH.Complexity.Structured

abbrev N_pottsSourceOrderedVertexAtProgram := natBitEncoding
abbrev NL_pottsSourceOrderedVertexAtProgram := listBitEncoding N_pottsSourceOrderedVertexAtProgram
noncomputable abbrev PottsSourceOrderedVertexAtProgram.Input :=
  prodBitEncoding pottsInputBitEncoding N_pottsSourceOrderedVertexAtProgram
open PottsSourceOrderedVertexAtProgram

/-- Standard polynomial-time TM2 for the canonical ordered vertex
number at a source-paid public dart number. Out-of-range indices
return zero, preserving totality. -/
noncomputable def pottsSourceOrderedVertexAtProgram :
    Program (PlanarPottsInput × ℕ) ℕ Input N_pottsSourceOrderedVertexAtProgram := by
  let source : Program _ _ Input pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding N_pottsSourceOrderedVertexAtProgram
  let index : Program _ _ Input N_pottsSourceOrderedVertexAtProgram :=
    projectSecond pottsInputBitEncoding N_pottsSourceOrderedVertexAtProgram
  let attachment : Program _ _ Input NL_pottsSourceOrderedVertexAtProgram :=
    pottsSourceOrderedAttachmentProgram.comp source
  let selected : Program _ _ Input N_pottsSourceOrderedVertexAtProgram :=
    (selectFramedListGetD N_pottsSourceOrderedVertexAtProgram 0).comp (index.fanout attachment)
  exact divTwo.comp selected

/-- The vertex program returns half the attachment code of a dart. -/
theorem pottsSourceOrderedVertexAtProgram_run
    (input : PlanarPottsInput) (dart : ℕ) :
    pottsSourceOrderedVertexAtProgram.run (input, dart) =
      ((pottsSourceOrderedAttachmentProgram.run input)[dart]?.getD 0) / 2 := by
  simp [pottsSourceOrderedVertexAtProgram]

/-- For an actual source dart, the TM2 result is exactly the ordered
presentation's dependent vertex label, with no guessed row index. -/
theorem pottsSourceOrderedVertexAtProgram_correct
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    pottsSourceOrderedVertexAtProgram.run (input, dart.val) =
      ((pottsSourceOrderedPresentation input).flagEquiv.symm dart).1.val := by
  rw [pottsSourceOrderedVertexAtProgram_run,
    pottsSourceOrderedAttachmentProgram_rawShape]
  simp [SymPlGH.Diagram.RawShapeCode.ofShapeCode,
    SymPlGH.Diagram.RawShapeCode.attachmentCode,
    MapOrderedShapePresentation.toShapeCode]

end SymPlGH.Bridge
