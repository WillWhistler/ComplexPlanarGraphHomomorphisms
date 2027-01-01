module

public import SymPlGH.Diagram.CodeClosedEdgeCutWellFormed
public import SymPlGH.Diagram.CodeGlueBipartite
/-!
# Cut a selected edge of a labelled numeric code

The cut changes only the shape tables. Its vertices retain their
ordered ports and the same arity-indexed labels, so palette membership
can be transported without inventing new signatures.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

/-- Expose the two ends of one selected edge as the final two ordered
boundary ports of a labelled code. -/
def cutEdge {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode)
    (selected : Fin code.shape.flag_count) :
    LabelledCode SignatureCode where
  shape := code.shape.cutEdge selected
  signatureCode := code.signatureCode

/-- Cutting a labelled edge cuts the shape. -/
@[simp] theorem cutEdge_shape {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode)
    (selected : Fin code.shape.flag_count) :
    (code.cutEdge selected).shape = code.shape.cutEdge selected := rfl

/-- Cutting a labelled edge keeps the vertex labels. -/
@[simp] theorem cutEdge_signatureCode {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode)
    (selected : Fin code.shape.flag_count)
    (vertex : Fin code.shape.vertexCount) :
    (code.cutEdge selected).signatureCode vertex =
      code.signatureCode vertex := rfl

/-- Cutting an edge of a well-formed labelled code gives a well-formed code. -/
theorem cutEdge_wellFormed {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode)
    (hwell : code.shape.WellFormed)
    (selected : Fin code.shape.flag_count) :
    (code.cutEdge selected).shape.WellFormed :=
  code.shape.cutEdge_wellFormed hwell selected

end SymPlGH.Diagram.LabelledCode
