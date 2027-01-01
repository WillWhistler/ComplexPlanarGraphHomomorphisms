module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedTypedRecord
public import SymPlGH.Problem.Counting.CountingCircuitFieldsSerializer
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine

/-!
# Printing fielded two-sorted inputs from canonical records

The checked circuit-row serializer already prints nested public lists of
binary naturals. The pair punctuation machine joins both mark families
and the underlying plane graph. The record certificate supplies the
typed palette indices without appearing in any output word.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

noncomputable section

abbrev alphabetBits := alphabetWordBitEncoding
abbrev TwoSortedFieldedPublicWriter.rowsBits :=
  listBitEncoding (listBitEncoding natBitEncoding)
open TwoSortedFieldedPublicWriter
abbrev TwoSortedFieldedPublicWriter.graphBits :=
  bitizedEncoding encodePlaneInput encodePlaneInput_injective

/-- Canonical numeric mark rows print their exact nested public list. -/
def fieldedMarkRowsWord :
    Program MarkRows (List Alphabet)
      rowsBits alphabetBits :=
  SymPlGH.Problem.CircuitFieldsSerializer.gateRowsWord.transport
    encodeMarkRows (by intro rows; rfl)

/-- The mark rows writer prints the encoded mark rows. -/
@[simp] theorem fieldedMarkRowsWord_run (rows : MarkRows) :
    fieldedMarkRowsWord.run rows = encodeMarkRows rows := rfl

/-- The already bitized public plane graph word changes only its
semantic output type. -/
def fieldedGraphWord :
    Program PlaneInput (List Alphabet)
      graphBits alphabetBits where
  run := encodePlaneInput
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := encodePlaneInput)
      (raw := (Program.identity graphBits).outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := id) (function := encodePlaneInput)
      (raw := (Program.identity graphBits).polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- The graph writer prints the encoded plane input. -/
@[simp] theorem fieldedGraphWord_run (input : PlaneInput) :
    fieldedGraphWord.run input = encodePlaneInput input := rfl

/-- The two canonical mark-row tables print the complete mark-pair word. -/
def fieldedMarkPairWord :
    Program (MarkRows × MarkRows) (List Alphabet)
      (prodBitEncoding rowsBits rowsBits) alphabetBits :=
  (SymPlGH.Problem.CircuitFieldsSerializer.pairWords.comp
    (fieldedMarkRowsWord.parallel fieldedMarkRowsWord)).transport
      encodeMarkPair (by intro rows; rfl)

/-- The mark pair writer prints the encoded mark pair. -/
@[simp] theorem fieldedMarkPairWord_run
    (rows : MarkRows × MarkRows) :
    fieldedMarkPairWord.run rows = encodeMarkPair rows := rfl

/-- The full canonical numeric record prints the exact nested fielded
public word, with graph, left marks and right marks in source order. -/
def fieldedCanonicalRecordWord :
    Program (PlaneInput × (MarkRows × MarkRows))
      (List Alphabet) canonicalRecordBits alphabetBits :=
  (SymPlGH.Problem.CircuitFieldsSerializer.pairWords.comp
    (fieldedGraphWord.parallel fieldedMarkPairWord)).transport
      (encodePair encodePlaneInput encodeMarkPair)
      (by intro record; rfl)

/-- The record writer prints the encoded canonical record. -/
@[simp] theorem fieldedCanonicalRecordWord_run
    (record : PlaneInput × (MarkRows × MarkRows)) :
    fieldedCanonicalRecordWord.run record =
      encodePair encodePlaneInput encodeMarkPair record := rfl

/-- A certified numeric record writes the exact bitized official
`FieldedInput` encoding. The record-to-input map is lossless. -/
def certifiedRecordToFieldedProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (CertifiedFieldedRecord P) (FieldedInput P)
      (BitEncoding.restrict canonicalRecordBits
        (FieldedRecordValid P))
      (fieldedInputBits P) := by
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      (BitEncoding.restrict canonicalRecordBits
        (FieldedRecordValid P))
      (fieldedInputBits P)
      (CertifiedFieldedRecord.toFieldedInput :
        CertifiedFieldedRecord P → FieldedInput P) := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := CertifiedFieldedRecord.toFieldedInput)
      (raw := fieldedCanonicalRecordWord.polytime)
    · intro record
      rfl
    · intro record
      change encodeAlphabetWord
          (encodePair encodePlaneInput encodeMarkPair record.val) =
        encodeAlphabetWord
          (encodeFieldedInput P
            (CertifiedFieldedRecord.toFieldedInput record))
      rw [encodeFieldedInput_eq_publicRecord P,
        CertifiedFieldedRecord.toFieldedInput_publicRecord]
  exact Program.ofPolytime _ _
    CertifiedFieldedRecord.toFieldedInput hpoly

/-- The writer converts a certified fielded record to its fielded input. -/
@[simp] theorem certifiedRecordToFieldedProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (record : CertifiedFieldedRecord P) :
    (certifiedRecordToFieldedProgram P).run record =
      record.toFieldedInput := rfl

/-- Converting an input to its record and back recovers it. -/
@[simp] theorem fieldedBitized_roundTrip
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    ((certifiedRecordToFieldedProgram P).comp
      (fieldedCertifiedRecordProgram P)).run input = input := by
  simp [Program.comp_run]

/-- Converting a record to an input and back recovers it. -/
@[simp] theorem fieldedCertifiedRecord_roundTrip
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (record : CertifiedFieldedRecord P) :
    ((fieldedCertifiedRecordProgram P).comp
      (certifiedRecordToFieldedProgram P)).run record = record := by
  simp [Program.comp_run]

end
end SymPlGH.TwoSorted
