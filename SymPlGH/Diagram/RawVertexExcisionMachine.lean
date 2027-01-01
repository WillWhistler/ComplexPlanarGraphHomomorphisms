module

public import SymPlGH.Complexity.TM2.BinaryVertexExcisionRecord.Router
public import SymPlGH.Diagram.RawVertexExcisionComplexity

/-!
# Standard finite bit machine for total raw vertex excision

The arbitrary-word record router is a composed finite TM2.  Canonical raw
shape records and vertex indices have exactly the same public input and
output bytes as the router's word-level view.  The two representation
equalities proved in `RawVertexExcisionComplexity` therefore transport the
router witness directly to total raw shape excision, including malformed
tables and out-of-range requests.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

/-- Total raw vertex excision is computed in polynomial time by a finite
standard TM2 under its exact public input and output encodings. -/
theorem exciseVertex_polytime :
    SymPlGH.Complexity.PolytimeComputable
      exciseVertexInputBitEncoding bitEncoding
      exciseVertexFromInput := by
  exact SymPlGH.Complexity.PolytimeComputable.transport_encoding
    vertexExcisionRecordWords
    exciseVertexFromInput
    vertexExcisionRecordWords_input_encode
    vertexExcisionRecordWords_output_encode
    Complexity.TM2BinaryVertexExcisionRecord.exciseVertex_polytime

end SymPlGH.Diagram.RawShapeCode
