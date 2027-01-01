module

public import SymPlGH.Diagram.RawVerticalFoldMachine
public import SymPlGH.Diagram.OrderedGadgetVerticalMachine
public import SymPlGH.Diagram.CodeLabelledWordEncoding

/-!
# Exact raw record of typed vertical composition

The raw nested fold closes exactly the same adjacent middle pairs as the
typed vertical fold. Its shape tables are literally the raw serialization
of the typed result, and each vertex-label bitstring survives unchanged.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Diagram

variable {R : Type} {d : ℕ}

private theorem ofShapeCode_castPortCount
    {m n : ℕ} (h : m = n)
    (gadget : OrderedGadget R d m) :
    RawShapeCode.ofShapeCode (gadget.castPortCount h).shape =
      RawShapeCode.ofShapeCode gadget.shape := by
  cases h
  rfl

private theorem encodedWords_castPortCount
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    {m n : ℕ} (h : m = n)
    (gadget : OrderedGadget R d m) :
    LabelledCode.encodedWords signatureEncoding
        (gadget.castPortCount h).toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        gadget.toLabelledCode := by
  cases h
  rfl

/-- One typed middle-pair closure matches the total raw pair-glue step. -/
theorem ofShapeCode_verticalStep
    (outer remaining : ℕ)
    (gadget : OrderedGadget R d
      (outer + (remaining + 1) +
        (remaining + 1) + outer)) :
    RawShapeCode.ofShapeCode
        (verticalStep outer remaining gadget).shape =
      (RawShapeCode.ofShapeCode gadget.shape).gluePair
        (outer + remaining) (outer + remaining + 1) := by
  unfold verticalStep
  rw [ofShapeCode_castPortCount]
  change RawShapeCode.ofShapeCode
      (gadget.shape.gluePair gadget.wellFormed
        (gadget.codePort (verticalLeftIndex outer remaining))
        (gadget.codePort (verticalRightIndex outer remaining))
        (gadget.codePort_ne
          (verticalLeftIndex_ne_rightIndex outer remaining))) = _
  rw [RawShapeCode.ofShapeCode_gluePair]
  simp only [codePort_val, verticalLeftIndex,
    verticalRightIndex]

/-- The complete typed fold and raw fold have identical shape records. -/
theorem ofShapeCode_verticalFold
    (outer remaining : ℕ)
    (gadget : OrderedGadget R d
      (outer + remaining + remaining + outer)) :
    RawShapeCode.ofShapeCode
        (OrderedGadget.verticalFold outer remaining gadget).shape =
      RawShapeCode.verticalFold outer remaining
        (RawShapeCode.ofShapeCode gadget.shape) := by
  induction remaining with
  | zero =>
      exact ofShapeCode_castPortCount _ gadget
  | succ remaining induction =>
      change RawShapeCode.ofShapeCode
          (OrderedGadget.verticalFold outer remaining
            (verticalStep outer remaining gadget)).shape =
        RawShapeCode.verticalFold outer remaining
          ((RawShapeCode.ofShapeCode gadget.shape).gluePair
            (outer + remaining) (outer + remaining + 1))
      rw [induction (verticalStep outer remaining gadget)]
      rw [ofShapeCode_verticalStep]

/-- One middle-pair closure retains the opaque encoding of every vertex
signature. -/
theorem encodedWords_verticalStep
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (outer remaining : ℕ)
    (gadget : OrderedGadget R d
      (outer + (remaining + 1) +
        (remaining + 1) + outer)) :
    LabelledCode.encodedWords signatureEncoding
        (verticalStep outer remaining gadget).toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        gadget.toLabelledCode := by
  unfold verticalStep
  rw [encodedWords_castPortCount]
  rfl

/-- The complete typed vertical fold leaves the entire framed label-word
list unchanged. -/
theorem encodedWords_verticalFold
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (outer remaining : ℕ)
    (gadget : OrderedGadget R d
      (outer + remaining + remaining + outer)) :
    LabelledCode.encodedWords signatureEncoding
        (OrderedGadget.verticalFold outer remaining gadget).toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        gadget.toLabelledCode := by
  induction remaining with
  | zero =>
      exact encodedWords_castPortCount
        signatureEncoding _ gadget
  | succ remaining induction =>
      change LabelledCode.encodedWords signatureEncoding
          (OrderedGadget.verticalFold outer remaining
            (verticalStep outer remaining gadget)).toLabelledCode =
        LabelledCode.encodedWords signatureEncoding
          gadget.toLabelledCode
      rw [induction (verticalStep outer remaining gadget)]
      exact encodedWords_verticalStep
        signatureEncoding outer remaining gadget

/-- The raw shape of a typed vertical product is the adjacent raw fold of
the juxtaposed input shapes. -/
theorem ofShapeCode_verticalCompose
    (width : ℕ)
    (first second : OrderedGadget R d (width + width)) :
    RawShapeCode.ofShapeCode
        (first.verticalCompose second).shape =
      RawShapeCode.verticalFold width width
        (RawShapeCode.ofShapeCode
          (first.juxtapose second).shape) := by
  unfold OrderedGadget.verticalCompose
  rw [ofShapeCode_verticalFold,
    ofShapeCode_castPortCount]

/-- The vertex-label word list is unaffected by the vertical closure. -/
theorem encodedWords_verticalCompose
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ)
    (first second : OrderedGadget R d (width + width)) :
    LabelledCode.encodedWords signatureEncoding
        (first.verticalCompose second).toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        (first.juxtapose second).toLabelledCode := by
  unfold OrderedGadget.verticalCompose
  rw [encodedWords_verticalFold,
    encodedWords_castPortCount]

end SymPlGH.Diagram.OrderedGadget
