module

public import SymPlGH.Diagram.CodeLabelledEncodingSize
public import SymPlGH.Diagram.CodeRawBackedSize

/-!
# Raw-backed encoding of dependent labelled codes

The shape is represented by its raw numeric tables; the dependent vertex
labels retain their finite-product encoding. Both this and the direct
representations decode every labelled code, and their bit lengths are
polynomially related. No machine translating between them is asserted.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

abbrev EncodedFields (SignatureCode : ℕ → Type) :=
  Σ shape : ShapeCode,
    (vertex : Fin shape.vertexCount) →
      SignatureCode (shape.arity vertex)

/-- A dependent labelled-code encoder parameterized by the shape
representation. -/
def withShapeBitEncoding {SignatureCode : ℕ → Type}
    (shapeEncoding : BitEncoding ShapeCode)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    BitEncoding (LabelledCode SignatureCode) where
  encode code :=
    (sigmaBitEncoding shapeEncoding
      (fun shape => finitePiBitEncoding
        (fun vertex => signatureEncoding (shape.arity vertex)))).encode
      (⟨code.shape, code.signatureCode⟩ : EncodedFields SignatureCode)
  decode bits := do
    let fields ←
      (sigmaBitEncoding shapeEncoding
        (fun shape => finitePiBitEncoding
          (fun vertex => signatureEncoding (shape.arity vertex)))).decode bits
    some ⟨fields.1, fields.2⟩
  decode_encode code := by
    rw [(sigmaBitEncoding shapeEncoding
      (fun shape => finitePiBitEncoding
        (fun vertex => signatureEncoding (shape.arity vertex)))).decode_encode]
    cases code
    rfl

/-- The raw-table shape representation with the dependent
vertex-label representation. -/
def rawBackedBitEncoding {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    BitEncoding (LabelledCode SignatureCode) :=
  withShapeBitEncoding ShapeCode.rawBackedBitEncoding signatureEncoding

/-- A labelled code is encoded in `2 * (shape size) + 1 + (size of its vertex signatures)` bits. -/
@[simp]
theorem withShapeBitEncoding_size {SignatureCode : ℕ → Type}
    (shapeEncoding : BitEncoding ShapeCode)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    (withShapeBitEncoding shapeEncoding signatureEncoding).size code =
      2 * shapeEncoding.size code.shape + 1 +
        (finitePiBitEncoding
          (fun vertex : Fin code.shape.vertexCount =>
            signatureEncoding (code.shape.arity vertex))).size
              code.signatureCode := by
  change
    (sigmaBitEncoding shapeEncoding
      (fun shape => finitePiBitEncoding
        (fun vertex => signatureEncoding (shape.arity vertex)))).size
      (⟨code.shape, code.signatureCode⟩ : EncodedFields SignatureCode) = _
  exact sigmaBitEncoding_size _ _ _

/-- The size of the raw-backed encoding of a labelled code is the size of its raw shape plus the
    sizes of its labels and framing. -/
@[simp]
theorem rawBackedBitEncoding_size {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    (rawBackedBitEncoding signatureEncoding).size code =
      2 * ShapeCode.rawBackedBitEncoding.size code.shape + 1 +
        (finitePiBitEncoding
          (fun vertex : Fin code.shape.vertexCount =>
            signatureEncoding (code.shape.arity vertex))).size
              code.signatureCode :=
  withShapeBitEncoding_size _ _ _

private theorem cube_dominates_add_one (n : ℕ) :
    n + 1 ≤ (n + 1) ^ 3 := by
  have h : 1 ≤ n + 1 := by omega
  simpa only [pow_one] using
    (Nat.pow_le_pow_right h (show 1 ≤ 3 by omega))

/-- Changing only the shape representation enlarges a labelled code by at
most a cubic in the original complete labelled-code length. -/
theorem rawBacked_size_le_direct_cubic
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    (rawBackedBitEncoding signatureEncoding).size code ≤
      2001 * ((bitEncoding signatureEncoding).size code + 1) ^ 3 := by
  let direct := (bitEncoding signatureEncoding).size code
  let labels :=
    (finitePiBitEncoding
      (fun vertex : Fin code.shape.vertexCount =>
        signatureEncoding (code.shape.arity vertex))).size
          code.signatureCode
  have hshape := ShapeCode.rawBacked_size_le_direct_cubic code.shape
  have hdirect := bitEncoding_size signatureEncoding code
  have hraw := rawBackedBitEncoding_size signatureEncoding code
  have hshapeBound : ShapeCode.bitEncoding.size code.shape ≤ direct := by
    dsimp [direct] at *
    omega
  have hlabels : labels ≤ direct := by
    dsimp [labels, direct] at *
    omega
  have hpow :
      (ShapeCode.bitEncoding.size code.shape + 1) ^ 3 ≤
        (direct + 1) ^ 3 := by gcongr
  have hrawShape :
      ShapeCode.rawBackedBitEncoding.size code.shape ≤
        1000 * (direct + 1) ^ 3 :=
    hshape.trans (Nat.mul_le_mul_left 1000 hpow)
  have hbase := cube_dominates_add_one direct
  nlinarith

/-- The direct labelled-code representation is also polynomially bounded
by the raw-backed one. -/
theorem direct_size_le_rawBacked_cubic
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    (bitEncoding signatureEncoding).size code ≤
      250001 * ((rawBackedBitEncoding signatureEncoding).size code + 1) ^ 3 := by
  let raw := (rawBackedBitEncoding signatureEncoding).size code
  let labels :=
    (finitePiBitEncoding
      (fun vertex : Fin code.shape.vertexCount =>
        signatureEncoding (code.shape.arity vertex))).size
          code.signatureCode
  have hshape := ShapeCode.direct_size_le_rawBacked_cubic code.shape
  have hdirect := bitEncoding_size signatureEncoding code
  have hraw := rawBackedBitEncoding_size signatureEncoding code
  have hshapeBound : ShapeCode.rawBackedBitEncoding.size code.shape ≤ raw := by
    dsimp [raw] at *
    omega
  have hlabels : labels ≤ raw := by
    dsimp [labels, raw] at *
    omega
  have hpow :
      (ShapeCode.rawBackedBitEncoding.size code.shape + 1) ^ 3 ≤
        (raw + 1) ^ 3 := by gcongr
  have hdirectShape :
      ShapeCode.bitEncoding.size code.shape ≤
        125000 * (raw + 1) ^ 3 :=
    hshape.trans (Nat.mul_le_mul_left 125000 hpow)
  have hbase := cube_dominates_add_one raw
  nlinarith

end SymPlGH.Diagram.LabelledCode
