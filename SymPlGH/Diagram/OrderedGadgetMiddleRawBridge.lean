module

public import SymPlGH.Diagram.OrderedGadgetMiddleFoldBoundary
public import SymPlGH.Diagram.OrderedGadgetIdentity
public import SymPlGH.Diagram.OrderedGadgetMiddleFoldRightPlanarity
public import SymPlGH.Diagram.OrderedGadgetVerticalRawBridge
public import SymPlGH.Diagram.OrderedGadgetRectangularVertical

/-!
# Exact raw record of asymmetric middle closure

The raw fold only uses the left offset and the number of middle pairs.
The right outer block can therefore have any width. Every typed closure
matches the corresponding raw table operation, while vertex-label words
remain unchanged.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Diagram

variable {R : Type} {d : ℕ}

private theorem ofShapeCode_middleCast
    {m n : ℕ} (h : m = n)
    (gadget : OrderedGadget R d m) :
    RawShapeCode.ofShapeCode (gadget.castPortCount h).shape =
      RawShapeCode.ofShapeCode gadget.shape := by
  cases h
  rfl

private theorem encodedWords_middleCast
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

/-- One typed asymmetric middle closure is the raw adjacent-pair glue. -/
theorem ofShapeCode_middleStep
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + (remaining + 1) +
        (remaining + 1) + right)) :
    RawShapeCode.ofShapeCode
        (middleStep left right remaining gadget).shape =
      (RawShapeCode.ofShapeCode gadget.shape).gluePair
        (left + remaining) (left + remaining + 1) := by
  unfold middleStep
  rw [ofShapeCode_middleCast]
  change RawShapeCode.ofShapeCode
      (gadget.shape.gluePair gadget.wellFormed
        (gadget.codePort (middleLeftIndex left right remaining))
        (gadget.codePort (middleRightIndex left right remaining))
        (gadget.codePort_ne
          (middleLeftIndex_ne_rightIndex left right remaining))) = _
  rw [RawShapeCode.ofShapeCode_gluePair]
  simp only [codePort_val, middleLeftIndex,
    middleRightIndex]

/-- The typed fold and uniform raw fold have literally the same shape
tables, even when the two outer blocks have unequal widths. -/
theorem ofShapeCode_middleFold
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + remaining + remaining + right)) :
    RawShapeCode.ofShapeCode
        (middleFold left right remaining gadget).shape =
      RawShapeCode.verticalFold left remaining
        (RawShapeCode.ofShapeCode gadget.shape) := by
  induction remaining with
  | zero =>
      exact ofShapeCode_middleCast _ gadget
  | succ remaining induction =>
      change RawShapeCode.ofShapeCode
          (middleFold left right remaining
            (middleStep left right remaining gadget)).shape =
        RawShapeCode.verticalFold left remaining
          ((RawShapeCode.ofShapeCode gadget.shape).gluePair
            (left + remaining) (left + remaining + 1))
      rw [induction (middleStep left right remaining gadget)]
      rw [ofShapeCode_middleStep]

/-- One asymmetric middle closure retains every encoded vertex label. -/
theorem encodedWords_middleStep
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + (remaining + 1) +
        (remaining + 1) + right)) :
    LabelledCode.encodedWords signatureEncoding
        (middleStep left right remaining gadget).toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        gadget.toLabelledCode := by
  unfold middleStep
  rw [encodedWords_middleCast]
  rfl

/-- The complete asymmetric middle fold preserves the full framed
vertex-label word list. -/
theorem encodedWords_middleFold
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + remaining + remaining + right)) :
    LabelledCode.encodedWords signatureEncoding
        (middleFold left right remaining gadget).toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        gadget.toLabelledCode := by
  induction remaining with
  | zero =>
      exact encodedWords_middleCast
        signatureEncoding _ gadget
  | succ remaining induction =>
      change LabelledCode.encodedWords signatureEncoding
          (middleFold left right remaining
            (middleStep left right remaining gadget)).toLabelledCode =
        LabelledCode.encodedWords signatureEncoding
          gadget.toLabelledCode
      rw [induction (middleStep left right remaining gadget)]
      exact encodedWords_middleStep
        signatureEncoding left right remaining gadget

/-- Rectangular composition has exactly the raw vertical-fold shape of
the juxtaposed input gadgets, with the input width as the left offset. -/
theorem ofShapeCode_rectangularVerticalCompose
    (a b c : ℕ)
    (first : OrderedGadget R d (a + b))
    (second : OrderedGadget R d (b + c)) :
    RawShapeCode.ofShapeCode
        (first.rectangularVerticalCompose second).shape =
      RawShapeCode.verticalFold a b
        (RawShapeCode.ofShapeCode
          (first.juxtapose second).shape) := by
  unfold rectangularVerticalCompose
  rw [ofShapeCode_middleFold, ofShapeCode_middleCast]

/-- Rectangular composition retains the entire framed vertex-label
word list of the juxtaposed gadgets. -/
theorem encodedWords_rectangularVerticalCompose
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (a b c : ℕ)
    (first : OrderedGadget R d (a + b))
    (second : OrderedGadget R d (b + c)) :
    LabelledCode.encodedWords signatureEncoding
        (first.rectangularVerticalCompose second).toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        (first.juxtapose second).toLabelledCode := by
  unfold rectangularVerticalCompose
  rw [encodedWords_middleFold,
    encodedWords_middleCast]

end SymPlGH.Diagram.OrderedGadget
