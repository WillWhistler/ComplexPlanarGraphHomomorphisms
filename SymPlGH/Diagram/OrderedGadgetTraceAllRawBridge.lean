module

public import SymPlGH.Diagram.OrderedGadgetTraceAll
public import SymPlGH.Diagram.OrderedGadgetMiddleRawBridge

/-!
# Raw-record bridge for complete operator trace

The typed trace closes the same adjacent middle pairs as the uniform raw
vertical fold at offset zero. Every vertex signature word is retained.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Diagram

variable {R : Type} {d : ℕ}

private theorem ofShapeCode_castPortCount
    {m n : ℕ} (h : m = n) (gadget : OrderedGadget R d m) :
    RawShapeCode.ofShapeCode (gadget.castPortCount h).shape =
      RawShapeCode.ofShapeCode gadget.shape := by
  cases h
  rfl

private theorem encodedWords_castPortCount
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    {m n : ℕ} (h : m = n) (gadget : OrderedGadget R d m) :
    LabelledCode.encodedWords signatureEncoding
        (gadget.castPortCount h).toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        gadget.toLabelledCode := by
  cases h
  rfl

/-- One last-wire trace has the expected raw pair-glue record. -/
theorem ofShapeCode_partialTraceLast (width : ℕ)
    (gadget : OrderedGadget R d ((width + 1) + (width + 1))) :
    RawShapeCode.ofShapeCode gadget.partialTraceLast.shape =
      (RawShapeCode.ofShapeCode gadget.shape).gluePair
        width (width + 1) := by
  unfold partialTraceLast
  rw [ofShapeCode_castPortCount]
  change RawShapeCode.ofShapeCode
      (gadget.shape.gluePair gadget.wellFormed
        (gadget.codePort (traceLastColumnPort width))
        (gadget.codePort (traceLastRowPort width))
        (gadget.codePort_ne
          (traceLastColumnPort_ne_rowPort width))) = _
  rw [RawShapeCode.ofShapeCode_gluePair]
  simp only [codePort_val, traceLastColumnPort, traceLastRowPort]

/-- The whole typed trace has precisely the uniform zero-offset raw fold
record, including every intermediate circle count. -/
theorem ofShapeCode_traceAll (width : ℕ)
    (gadget : OrderedGadget R d (width + width)) :
    RawShapeCode.ofShapeCode (traceAll width gadget).shape =
      RawShapeCode.verticalFold 0 width
        (RawShapeCode.ofShapeCode gadget.shape) := by
  induction width with
  | zero =>
      change RawShapeCode.ofShapeCode
          (gadget.castPortCount (by omega)).shape =
        RawShapeCode.ofShapeCode gadget.shape
      exact ofShapeCode_castPortCount _ gadget
  | succ width induction =>
      rw [RawShapeCode.verticalFold_succ]
      simp only [Nat.zero_add]
      change RawShapeCode.ofShapeCode
          (traceAll width gadget.partialTraceLast).shape =
        RawShapeCode.verticalFold 0 width
          ((RawShapeCode.ofShapeCode gadget.shape).gluePair
            width (width + 1))
      rw [induction gadget.partialTraceLast,
        ofShapeCode_partialTraceLast]

/-- One pair glue retains every framed vertex-signature word. -/
theorem encodedWords_partialTraceLast
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ)
    (gadget : OrderedGadget R d ((width + 1) + (width + 1))) :
    LabelledCode.encodedWords signatureEncoding
        gadget.partialTraceLast.toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        gadget.toLabelledCode := by
  unfold partialTraceLast
  rw [encodedWords_castPortCount]
  rfl

/-- The complete trace preserves the whole framed vertex-label list. -/
theorem encodedWords_traceAll
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ)
    (gadget : OrderedGadget R d (width + width)) :
    LabelledCode.encodedWords signatureEncoding
        (traceAll width gadget).toLabelledCode =
      LabelledCode.encodedWords signatureEncoding
        gadget.toLabelledCode := by
  induction width with
  | zero =>
      change LabelledCode.encodedWords signatureEncoding
          (gadget.castPortCount (by omega)).toLabelledCode =
        LabelledCode.encodedWords signatureEncoding
          gadget.toLabelledCode
      exact encodedWords_castPortCount signatureEncoding _ gadget
  | succ width induction =>
      change LabelledCode.encodedWords signatureEncoding
          (traceAll width gadget.partialTraceLast).toLabelledCode =
        LabelledCode.encodedWords signatureEncoding
          gadget.toLabelledCode
      rw [induction gadget.partialTraceLast,
        encodedWords_partialTraceLast]

end SymPlGH.Diagram.OrderedGadget
