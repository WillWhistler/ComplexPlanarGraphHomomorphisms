module

public import SymPlGH.Bridge.PaletteActual.PaletteActualSquareWordInsertionProgram
public import SymPlGH.Bridge.ActualLabelledVerticalFoldMachine
public import SymPlGH.Bridge.ActualLabelledRawJuxtaposeMachine
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Diagram.OrderedGadgetAnyWidthIdentitySize

/-!
# Costed chosen palette labels for actual square-gadget words

A fixed actual generator carries one chosen palette label for each
vertex. The word constructor composes these chosen certificates, and
the label printer emits their complete shore/index stream. It never
searches a signature table for a matching palette entry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F A : Type} [Field F] [Fintype A]
variable {d width : ℕ} {palette : Palette F d}

/-- One fixed chosen palette certificate for each actual generator. -/
noncomputable def ActualSquareWordResources.generatorCertificate
    (R : ActualSquareWordResources palette width A) (a : A) :
    {cert : PaletteFlagGadget palette (R.generator a).val //
      cert.IsStandard} := by
  let witness := (R.generator a).property.2
  exact ⟨Classical.choose witness, Classical.choose_spec witness⟩

/-- Coherent chosen labels for the entire physical positive word. -/
noncomputable def ActualSquareWordResources.wordCertificate
    (R : ActualSquareWordResources palette width A) :
    (letters : List A) →
      {cert : PaletteFlagGadget palette (R.word letters).val //
        cert.IsStandard}
  | [] => by
      change {cert : PaletteFlagGadget palette
          (OrderedGadget.identity F d width) // cert.IsStandard}
      exact ⟨PaletteFlagGadget.identity palette width,
        PaletteFlagGadget.identity_isStandard palette width⟩
  | a :: tail => by
      let prior := R.wordCertificate tail
      let next := R.generatorCertificate a
      change {cert : PaletteFlagGadget palette
          ((R.word tail).val.rectangularVerticalCompose
            (R.generator a).val) // cert.IsStandard}
      exact ⟨prior.val.rectangularVerticalCompose next.val
          prior.property next.property,
        PaletteFlagGadget.rectangularVerticalCompose_isStandard
          prior.val next.val prior.property next.property⟩

noncomputable def chosenWords
    (R : ActualSquareWordResources palette width A) (a : A) :
    List (List Bool) :=
  LabelledCode.encodedWords closedVertexLabelEncoding
    (R.generatorCertificate a).val.labelledCode

omit [Fintype A] in
/-- The labels of a composed word are the labels of the previous
word followed by those of its newly appended physical generator. -/
theorem ActualSquareWordResources.wordCertificate_words_cons
    (R : ActualSquareWordResources palette width A)
    (a : A) (tail : List A) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (R.wordCertificate (a :: tail)).val.labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        (R.wordCertificate tail).val.labelledCode ++
      chosenWords R a := by
  let prior := R.wordCertificate tail
  let next := R.generatorCertificate a
  change LabelledCode.encodedWords closedVertexLabelEncoding
      (prior.val.rectangularVerticalCompose next.val
        prior.property next.property).labelledCode = _
  have hfold := PaletteFlagGadget.rectangularVerticalCompose_labelWords
    prior.val next.val prior.property next.property
  have hjoin := paletteLabelRawJuxtaposeProgram_actual_run
    prior.val next.val
  rw [hfold]
  exact (congrArg Prod.snd hjoin).symm

omit [Fintype A] in
/-- The framed chosen-label stream is a reversed-letter flat map.
The reversal matches the physical word's source-order matrix product. -/
theorem ActualSquareWordResources.wordCertificate_words
    (R : ActualSquareWordResources palette width A)
    (letters : List A) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (R.wordCertificate letters).val.labelledCode =
      (letters.reverse.map (chosenWords R)).flatten := by
  induction letters with
  | nil =>
      simp only [ActualSquareWordResources.wordCertificate,
        LabelledCode.encodedWords, PaletteFlagGadget.labelledCode,
        List.reverse_nil, List.map_nil, List.flatten_nil]
      simpa [ActualSquareWordResources.word,
        RectangularGadgetClass.positiveWordActual] using
        (OrderedGadget.identity_vertexCount (R := F) (d := d) width)
  | cons a tail ih =>
      rw [R.wordCertificate_words_cons, ih]
      simp [List.reverse_cons, List.map_append, List.flatten_append,
        chosenWords]

/-- Read the physical gadget's raw numeric shape from its complete
raw-backed tensor-table encoding. This copies no signature bytes to
the output. -/
noncomputable def actualSquareWordRawShapeProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (OrderedGadget F d (width + width)) RawShapeCode
      (rawBackedBitEncoding signatureEncoding)
      RawShapeCode.bitEncoding where
  run gadget := RawShapeCode.ofShapeCode gadget.shape
  outputSize := by
    let wordsEncoding := listBitEncoding bitstringEncoding
    let raw := projectFirst RawShapeCode.bitEncoding wordsEncoding
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun gadget : OrderedGadget F d (width + width) =>
        (RawShapeCode.ofShapeCode gadget.shape,
          LabelledCode.encodedWords signatureEncoding
            gadget.toLabelledCode))
      (function := fun gadget : OrderedGadget F d (width + width) =>
        RawShapeCode.ofShapeCode gadget.shape)
      (raw := raw.outputSize)
    · intro gadget
      rfl
    · intro gadget
      rfl
  polytime := by
    let wordsEncoding := listBitEncoding bitstringEncoding
    let raw := projectFirst RawShapeCode.bitEncoding wordsEncoding
    apply PolytimeComputable.transport_encoding
      (inputMap := fun gadget : OrderedGadget F d (width + width) =>
        (RawShapeCode.ofShapeCode gadget.shape,
          LabelledCode.encodedWords signatureEncoding
            gadget.toLabelledCode))
      (function := fun gadget : OrderedGadget F d (width + width) =>
        RawShapeCode.ofShapeCode gadget.shape)
      (raw := raw.polytime)
    · intro gadget
      rfl
    · intro gadget
      rfl

def chosenWordListEncoding : BitEncoding (List (List Bool)) :=
  listBitEncoding bitstringEncoding

/-- Finite chosen-label lookup, reversal, framed map and flatten are
all actual standard-TM2 operations. -/
noncomputable def actualSquareChosenWordsProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A) :
    Program (List A) (List (List Bool))
      (listBitEncoding letterEncoding) chosenWordListEncoding := by
  let table := ofFiniteDomain letterEncoding chosenWordListEncoding
    (chosenWords R)
  let mapped := mapFramedList table
  exact (flattenFramedList bitstringEncoding).comp
    (mapped.comp (reverseFramedList letterEncoding))

/-- The chosen words program encodes the labels of the square word. -/
@[simp] theorem actualSquareChosenWordsProgram_run
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A) (letters : List A) :
    (actualSquareChosenWordsProgram R letterEncoding).run letters =
      LabelledCode.encodedWords closedVertexLabelEncoding
        (R.wordCertificate letters).val.labelledCode := by
  change (letters.reverse.map (chosenWords R)).flatten = _
  exact (R.wordCertificate_words letters).symm

/-- The actual physical shape and all chosen `(shore,index)` labels
are printed together in the raw-backed palette-code representation. -/
noncomputable def actualSquarePaletteMetadataProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (List A) (RawShapeCode × List (List Bool))
      (listBitEncoding letterEncoding)
      (prodBitEncoding RawShapeCode.bitEncoding
        chosenWordListEncoding) := by
  let shape := (actualSquareWordRawShapeProgram
      (width := width) signatureEncoding).comp
    (actualSquareWordProgram R letterEncoding signatureEncoding)
  exact shape.fanout (actualSquareChosenWordsProgram R letterEncoding)

/-- The metadata program writes the raw label words of the square word. -/
@[simp] theorem actualSquarePaletteMetadataProgram_run
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (letters : List A) :
    (actualSquarePaletteMetadataProgram R letterEncoding
      signatureEncoding).run letters =
        paletteLabelRawWords
          (R.wordCertificate letters).val.labelledCode := by
  change (RawShapeCode.ofShapeCode
      ((actualSquareWordProgram R letterEncoding
        signatureEncoding).run letters).shape,
      (actualSquareChosenWordsProgram R letterEncoding).run letters) = _
  rw [actualSquareWordProgram_run,
    actualSquareChosenWordsProgram_run]
  rfl

/-- The metadata bytes are exactly the raw-backed encoding of the
chosen-label palette code of the physical word. -/
theorem actualSquarePaletteMetadataProgram_encode
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (letters : List A) :
    (prodBitEncoding RawShapeCode.bitEncoding
      chosenWordListEncoding).encode
        ((actualSquarePaletteMetadataProgram R letterEncoding
          signatureEncoding).run letters) =
      closedLabelledRawBackedBitEncoding.encode
        (R.wordCertificate letters).val.labelledCode := by
  rw [actualSquarePaletteMetadataProgram_run]
  exact paletteLabelRawWords_encode _

/-- A standard polynomial-time program prints the full original-palette
labelled code of every actual square word. The output labels are
specific chosen palette positions, including when multiple positions
decode to the same tensor. -/
noncomputable def actualSquarePaletteLabelledProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (List A) (LabelledCode (fun _ => Bool × ℕ))
      (listBitEncoding letterEncoding)
      closedLabelledRawBackedBitEncoding where
  run letters := (R.wordCertificate letters).val.labelledCode
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (rawFunction := (actualSquarePaletteMetadataProgram R
        letterEncoding signatureEncoding).run)
      (function := fun letters =>
        (R.wordCertificate letters).val.labelledCode)
      (fun _ => rfl)
      (actualSquarePaletteMetadataProgram_encode R
        letterEncoding signatureEncoding)
      (actualSquarePaletteMetadataProgram R
        letterEncoding signatureEncoding).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := id)
      (rawFunction := (actualSquarePaletteMetadataProgram R
        letterEncoding signatureEncoding).run)
      (function := fun letters =>
        (R.wordCertificate letters).val.labelledCode)
      (fun _ => rfl)
      (actualSquarePaletteMetadataProgram_encode R
        letterEncoding signatureEncoding)
      (actualSquarePaletteMetadataProgram R
        letterEncoding signatureEncoding).polytime

/-- The labelled program writes the labelled code of the square word. -/
@[simp] theorem actualSquarePaletteLabelledProgram_run
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (letters : List A) :
    (actualSquarePaletteLabelledProgram R letterEncoding
      signatureEncoding).run letters =
        (R.wordCertificate letters).val.labelledCode := rfl

end SymPlGH.Bridge
