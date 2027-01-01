module

public import SymPlGH.Bridge.MixedNumericPhysicalCodeHeaderProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Diagram.CodeClosedPairingDartEquiv
public import SymPlGH.Statement.Defs

/-!
# Finite TM2 check of every numeric palette label

The raw-backed numeric code carries its labels as a framed list of canonical
natural words. This file proves that the same bytes can be viewed as a raw
shape paired with a `List ℕ`, then checks each label against one fixed palette
length. The check does not inspect vertex arities, ports, sorts, or variance.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram
open SymPlGH.Statement

abbrev MixedNumericPhysicalCodeLabelBoundProgram.NumericCode := LabelledCode (fun _ => ℕ)
open MixedNumericPhysicalCodeLabelBoundProgram

/-- The bit encoding of `RawShapeCode × List ℕ`. -/
abbrev mixedNumericRawLabelEncoding :
    BitEncoding (RawShapeCode × List ℕ) :=
  prodBitEncoding RawShapeCode.bitEncoding
    (listBitEncoding natBitEncoding)

/-- The numeric-label payload, before encoding any vertex label. -/
def mixedNumericPhysicalCodeRawLabels
    (code : NumericCode) : RawShapeCode × List ℕ :=
  (RawShapeCode.ofShapeCode code.shape,
    List.ofFn code.signatureCode)

/-- Reinterpreting the official raw-backed numeric code as a raw shape and
canonical framed natural-label list changes no bit, even at zero vertices. -/
theorem mixedNumericPhysicalCodeRawLabels_encode
    (code : NumericCode) :
    mixedNumericRawLabelEncoding.encode
      (mixedNumericPhysicalCodeRawLabels code) =
    (LabelledCode.rawBackedBitEncoding
      (fun _ => natBitEncoding)).encode code := by
  have hwords :
      LabelledCode.encodedWords (fun _ => natBitEncoding) code =
        (List.ofFn code.signatureCode).map natBitEncoding.encode := by
    simp [LabelledCode.encodedWords, List.map_ofFn, Function.comp_def]
  have hlist := listBitEncoding_encode_map_of_encode_eq
    natBitEncoding bitstringEncoding natBitEncoding.encode
    (by intro value; rfl)
    (List.ofFn code.signatureCode)
  change productFirstFrame
      (RawShapeCode.bitEncoding.encode
        (RawShapeCode.ofShapeCode code.shape)) ++
      (listBitEncoding natBitEncoding).encode
        (List.ofFn code.signatureCode) =
    productFirstFrame
      (RawShapeCode.bitEncoding.encode
        (RawShapeCode.ofShapeCode code.shape)) ++
      (listBitEncoding bitstringEncoding).encode
        (LabelledCode.encodedWords
          (fun _ => natBitEncoding) code)
  rw [hwords, hlist]

/-- The first-failure scanner accepts precisely when every framed Boolean
entry is true, including the empty row. -/
noncomputable def allTrueFramedListProgram :
    Program (List Bool) Bool
      (listBitEncoding boolBitEncoding) boolBitEncoding := by
  let row := listBitEncoding boolBitEncoding
  let falseTarget := constant row boolBitEncoding false
  let firstFailure := (firstIndexFramedList boolBitEncoding).comp
    (falseTarget.fanout (Program.identity row))
  let rowLength := lengthFramedList boolBitEncoding
  exact equal.comp (firstFailure.fanout rowLength)

/-- The all-true program decides whether every bit of the row is true. -/
@[simp] theorem allTrueFramedListProgram_run
    (row : List Bool) :
    allTrueFramedListProgram.run row =
      decide (∀ bit ∈ row, bit = true) := by
  change decide (row.idxOf false = row.length) = _
  simp [List.idxOf_eq_length_iff]

end SymPlGH.Bridge
