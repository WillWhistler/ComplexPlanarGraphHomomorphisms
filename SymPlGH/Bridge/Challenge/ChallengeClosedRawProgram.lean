module

public import SymPlGH.Bridge.Challenge.ChallengeClosedAttachmentUniform
public import SymPlGH.Bridge.Challenge.ChallengeClosedReadyFields
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# One standard machine for the closed raw record

Each field machine emits a framed row. Fixed-field nested-list append then
serialises the unchecked record exactly as `RawShapeCode.bitEncoding` does.
The attachment and pairing candidates are total on malformed inputs and
agree with the intended closed record under unit incidence.
-/

@[expose] public section

namespace SymPlGH.Bridge.ClosedRawProgram

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The bit encoding of `List ℕ`, as lists encoded by `natBitEncoding`. -/
abbrev rowEncoding : BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding

/-- The bit encoding of `List (List ℕ)`, as lists encoded by `rowEncoding`. -/
abbrev rowsEncoding : BitEncoding (List (List ℕ)) :=
  listBitEncoding rowEncoding

/-- The total candidate differs from the proof-free formula only when
malformed port counts prevent the frame-driven lists from having `2e`
entries. -/
noncomputable def candidateShape (code : RawCode) : RawShapeCode :=
  { closedRawShape code with
    attach := ClosedAttachmentUniform.attachmentFromPortFrames code
    pairing := ClosedPairingUniform.pairingFromPortFrames code }

/-- The candidate shape of a raw code is its closed raw shape. -/
theorem candidateShape_eq_closedRawShape (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    candidateShape code = closedRawShape code := by
  simp [candidateShape,
    ClosedAttachmentUniform.attachmentFromPortFrames_eq_closedRawShape
      code hleft hright,
    ClosedPairingUniform.pairingFromPortFrames_eq_closedRawShape
      code hleft hright]

/-- A field already produced as a row becomes one outer record frame. -/
noncomputable def wrapRow
    (field : Program RawCode (List ℕ)
      rawCodeBitEncoding rowEncoding) :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  (singletonFramedList rowEncoding).comp field

/-- A scalar field becomes a singleton inner row and one outer frame. -/
noncomputable def wrapScalar
    (field : Program RawCode ℕ
      rawCodeBitEncoding natBitEncoding) :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapRow ((singletonFramedList natBitEncoding).comp field)

/-- Join two certified record fragments in their stated field order. -/
noncomputable def appendFields
    (first second : Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding) :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  (appendFramedList rowEncoding).comp
    (first.fanout second)

/-- The appended fields program concatenates the outputs of the two field programs. -/
@[simp] theorem appendFields_run
    (first second : Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding)
    (code : RawCode) :
    (appendFields first second).run code =
      first.run code ++ second.run code :=
  rfl

/-- The flag-count field of the closed raw record. -/
noncomputable def flagField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapScalar ClosedCountsUniform.flagCountProgram

/-- The vertex-count field of the closed raw record. -/
noncomputable def vertexField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapScalar ClosedCountsUniform.vertexCountProgram

/-- A field holding zero. -/
noncomputable def zeroField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  constant rawCodeBitEncoding rowsEncoding [[0]]

/-- The attachment field of the closed raw record. -/
noncomputable def attachField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapRow ClosedAttachmentUniform.program

/-- The pairing field of the closed raw record. -/
noncomputable def pairingField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapRow ClosedPairingUniform.program

/-- The arity field of the closed raw record. -/
noncomputable def arityField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapRow ClosedArityUniform.program

/-- An empty field. -/
noncomputable def emptyField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  constant rawCodeBitEncoding rowsEncoding [[]]

/-- Eight fixed fields followed by the variable-length vertex-port rows. -/
noncomputable def serialiseProgram :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  appendFields
    (appendFields
      (appendFields
        (appendFields
          (appendFields
            (appendFields
              (appendFields
                (appendFields flagField vertexField)
                zeroField)
              zeroField)
            attachField)
          pairingField)
        arityField)
      emptyField)
    ClosedPortTableUniform.program

/-- The serialise program returns the serialisation of the candidate shape of the code. -/
theorem serialiseProgram_run (code : RawCode) :
    serialiseProgram.run code =
      (candidateShape code).serialise := by
  unfold serialiseProgram
  rw [appendFields_run]
  simp [candidateShape,
    RawShapeCode.serialise, flagField, vertexField,
    zeroField, attachField, pairingField,
    arityField, emptyField, wrapScalar, wrapRow,
    closedRawShape]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The final raw shape encoding is byte-for-byte its nested-list
serialisation. This transports the same machine witness to the record
type without a new parser. -/
noncomputable def shapeProgram :
    Program RawCode RawShapeCode
      rawCodeBitEncoding RawShapeCode.bitEncoding where
  run := candidateShape
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := candidateShape)
      (fun _ => rfl)
      (fun code => by
        rw [serialiseProgram_run]
        rfl)
      serialiseProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := candidateShape)
      (fun _ => rfl)
      (fun code => by
        rw [serialiseProgram_run]
        rfl)
      serialiseProgram.polytime

/-- Pair the complete raw shape with its side-tagged palette labels. -/
noncomputable def labelledProgram :
    Program RawCode (RawShapeCode × List (Bool × ℕ))
      rawCodeBitEncoding closedRawOutputFieldsEncoding :=
  shapeProgram.fanout ClosedLabelsUniform.program

/-- The canonical bytes emitted by the complete total constructor. -/
noncomputable def candidateWord (code : RawCode) : List Bool :=
  closedRawOutputFieldsEncoding.encode
    (candidateShape code, closedRawLabelRows code)

/-- The same standard machine can expose its output as an ordinary bit
string because `bitstringEncoding` is the identity on bytes. -/
noncomputable def wordProgram :
    Program RawCode (List Bool)
      rawCodeBitEncoding bitstringEncoding where
  run := candidateWord
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (rawFunction := labelledProgram.run)
      (rawOutputEncoding := closedRawOutputFieldsEncoding)
      (inputMap := id)
      (function := candidateWord)
      (fun _ => rfl)
      (fun _ => rfl)
      labelledProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (rawFunction := labelledProgram.run)
      (rawOutputEncoding := closedRawOutputFieldsEncoding)
      (inputMap := id)
      (function := candidateWord)
      (fun _ => rfl)
      (fun _ => rfl)
      labelledProgram.polytime

/-- For a code with unit incidence on both sides, the candidate word is the closed raw-backed
    labelled word. -/
theorem candidateWord_eq_closedRawBackedLabelledWord
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    candidateWord code = closedRawBackedLabelledWord code := by
  unfold candidateWord
  rw [candidateShape_eq_closedRawShape code hleft hright]
  exact (closedRawBackedLabelledWord_eq_product code).symm

/-- The candidate word is computable in polynomial time. -/
theorem candidateWord_polytime :
    PolytimeComputable rawCodeBitEncoding
      bitstringEncoding candidateWord :=
  wordProgram.polytime

end SymPlGH.Bridge.ClosedRawProgram
