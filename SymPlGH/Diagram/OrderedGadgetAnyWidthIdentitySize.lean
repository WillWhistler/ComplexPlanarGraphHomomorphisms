module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthHorizontalMachine
public import SymPlGH.Diagram.OrderedGadgetIdentity
public import SymPlGH.Diagram.CodeRawBackedSize

/-!
# Encoded size of identity rows at input-selected widths

The width is carried in unary alongside the complete operator word. This
module bounds the latter uniformly and defines a decodable state encoding
whose word for `n` is exactly the full identity gadget at width `n`.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity

variable {R : Type} {d : ℕ}

private theorem castPortCount_shape
    {m n : ℕ} (h : m = n) (gadget : OrderedGadget R d m) :
    (gadget.castPortCount h).shape = gadget.shape := by
  cases h
  rfl

/-- Identity rows have no internal vertices. -/
theorem identity_vertexCount (width : ℕ) :
    (identity R d width).shape.vertexCount = 0 := by
  induction width with
  | zero => rfl
  | succ width induction =>
      rw [identity_succ]
      unfold horizontalJuxtapose
      rw [castPortCount_shape]
      have hfirst := (rotateExternalN_shape_dimensions
        width (identity R d width)).2.1
      have hsecond := (rotateExternalN_shape_dimensions
        (width + 1 + 1)
        (((identity R d width).rotateExternalN width).juxtapose
          (strand R d))).2.1
      rw [hsecond]
      change ((identity R d width).rotateExternalN width).shape.vertexCount +
        (strand R d).shape.vertexCount = 0
      rw [hfirst, induction]
      rfl

/-- The complete operator word of an identity row has polynomial length
in its unary width, uniformly over coefficient and signature encodings. -/
theorem anyWidthIdentity_encodedSize_le
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ) :
    (anyWidthOperatorBitEncoding signatureEncoding).size
        (⟨width, identity R d width⟩ : AnyWidthOperator R d) ≤
      (4 * (1000 * 125001 ^ 3) + 9) * (width + 1) ^ 9 := by
  let gadget := identity R d width
  let shapeSize := ShapeCode.rawBackedBitEncoding.size gadget.shape
  have hitem : gadget.shape.itemCount = 4 * width := by
    exact identity_itemCount R d width
  have hdirect : ShapeCode.bitEncoding.size gadget.shape ≤
      125000 * (width + 1) ^ 3 := by
    calc
      _ ≤ 1000 * (gadget.shape.itemCount + 1) ^ 3 :=
        ShapeCode.bitEncoding_size_le_cubic _
      _ = 1000 * (4 * width + 1) ^ 3 := by rw [hitem]
      _ ≤ 1000 * (5 * (width + 1)) ^ 3 := by gcongr; omega
      _ = 125000 * (width + 1) ^ 3 := by ring
  have hpower : 1 ≤ (width + 1) ^ 3 :=
    Nat.one_le_pow 3 (width + 1) (by omega)
  have hinner : ShapeCode.bitEncoding.size gadget.shape + 1 ≤
      125001 * (width + 1) ^ 3 := by omega
  have hshape : shapeSize ≤
      (1000 * 125001 ^ 3) * (width + 1) ^ 9 := by
    calc
      _ ≤ 1000 *
          (ShapeCode.bitEncoding.size gadget.shape + 1) ^ 3 :=
        ShapeCode.rawBacked_size_le_direct_cubic _
      _ ≤ 1000 * (125001 * (width + 1) ^ 3) ^ 3 := by gcongr
      _ = (1000 * 125001 ^ 3) * (width + 1) ^ 9 := by ring
  have hlabels :
      (finitePiBitEncoding
        (fun vertex : Fin gadget.shape.vertexCount =>
          signatureEncoding (gadget.shape.arity vertex))).size
            gadget.signature = 2 := by
    have hvertices : gadget.shape.vertexCount = 0 :=
      identity_vertexCount (R := R) (d := d) width
    simp [BitEncoding.size, finitePiBitEncoding, hvertices]
    decide
  have hsize :
      (anyWidthOperatorBitEncoding signatureEncoding).size
          (⟨width, gadget⟩ : AnyWidthOperator R d) =
        4 * shapeSize + 7 + 2 * (width + 1) := by
    change ((anyWidthOperatorBitEncoding signatureEncoding).encode
      (⟨width, gadget⟩ : AnyWidthOperator R d)).length = _
    rw [anyWidthOperatorBitEncoding_encode]
    change (prodBitEncoding
      (anyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding).size
        (rawOperator (⟨width, gadget⟩ : AnyWidthOperator R d)) = _
    rw [prodBitEncoding_size]
    change 2 * (LabelledCode.rawBackedBitEncoding
        signatureEncoding).size gadget.toLabelledCode + 1 +
        unaryNatBitEncoding.size width = _
    rw [LabelledCode.rawBackedBitEncoding_size,
      unaryNatBitEncoding_size]
    change 2 * (2 * shapeSize + 1 +
      (finitePiBitEncoding
        (fun vertex : Fin gadget.shape.vertexCount =>
          signatureEncoding (gadget.shape.arity vertex))).size
            gadget.signature) + 1 + 2 * (width + 1) = _
    rw [hlabels]
    omega
  have hbase : width + 1 ≤ (width + 1) ^ 9 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 1 ≤ width + 1)
        (by omega : 1 ≤ 9))
  rw [hsize]
  omega

/-- Decode an identity-state word by its checked operator width. Encoding
`n` emits exactly the full typed identity operator at width `n`. -/
noncomputable def identityWordEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding ℕ where
  encode width :=
    (anyWidthOperatorBitEncoding signatureEncoding).encode
      (⟨width, identity R d width⟩ : AnyWidthOperator R d)
  decode bits :=
    (anyWidthOperatorBitEncoding signatureEncoding).decode bits |>.map Sigma.fst
  decode_encode width := by
    rw [(anyWidthOperatorBitEncoding signatureEncoding).decode_encode]
    rfl

/-- The encoded identity of width `width` has size at most `(4 * (1000 * 125001 ^ 3) + 9) * (width
    + 1) ^ 9`. -/
theorem identityWordEncoding_size_le
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ) :
    (identityWordEncoding signatureEncoding).size width ≤
      (4 * (1000 * 125001 ^ 3) + 9) * (width + 1) ^ 9 :=
  anyWidthIdentity_encodedSize_le signatureEncoding width

/-- The encoded size of the identity is at least its width. -/
theorem identityWordEncoding_size_atLeast_width
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ) :
    width ≤ (identityWordEncoding signatureEncoding).size width := by
  rw [show (identityWordEncoding signatureEncoding).size width =
      2 * (anyWidthGadgetBitEncoding signatureEncoding).size
        (⟨width + width, identity R d width⟩ : AnyWidthGadget R d) +
        1 + unaryNatBitEncoding.size width by
        exact prodBitEncoding_size _ _ _]
  have h := value_le_unaryNatBitEncoding_size width
  omega

end SymPlGH.Diagram.OrderedGadget
