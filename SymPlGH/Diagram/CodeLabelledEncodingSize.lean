module

public import SymPlGH.Diagram.CodeLabelledEncoding
public import SymPlGH.Complexity.SizeRelation

/-!
# Size bounds for labelled numeric shapes

For a fixed finite palette, every vertex-label code has a uniform size
bound. The shape encoding already pays for every vertex, so adding those
bounded labels increases encoded length only linearly. The statements here
are generic over the label types and their arity-dependent encodings.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

/-- Uniformly bounded vertex-label codes give a linear bit-size bound in
the encoded shape length. -/
theorem bitEncoding_size_le_linear_shape
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) (labelBound : ℕ)
    (hlabels : ∀ vertex : Fin code.shape.vertexCount,
      (signatureEncoding (code.shape.arity vertex)).size
        (code.signatureCode vertex) ≤ labelBound) :
    (bitEncoding signatureEncoding).size code ≤
      (2 * labelBound + 5) *
        (ShapeCode.bitEncoding.size code.shape + 1) := by
  have htable := finitePiBitEncoding_size_le
    (fun vertex : Fin code.shape.vertexCount =>
      signatureEncoding (code.shape.arity vertex))
    code.signatureCode labelBound hlabels
  have hvertex :=
    ShapeCode.tableItemCount_le_bitEncoding_size code.shape
  have hvertexCount : code.shape.vertexCount ≤
      ShapeCode.bitEncoding.size code.shape := by omega
  have hvertexMul := Nat.mul_le_mul_right
    (labelBound + 1) hvertexCount
  rw [bitEncoding_size]
  nlinarith

end SymPlGH.Diagram.LabelledCode
