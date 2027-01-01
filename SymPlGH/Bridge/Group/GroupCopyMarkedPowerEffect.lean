module

public import SymPlGH.Bridge.Group.GroupCopyMarkDiagonalActual
public import SymPlGH.Bridge.PaletteActual.PaletteActualSquareWordLabelProgram
public import SymPlGH.Bridge.Palette.PaletteFlagGadgetBoundarySide

/-!
# Actual pure-boundary powers of a copied mark

An actual uniform right-shore effect caps a positive word of copied-mark
diagonal operators. The resulting gadget has only the input boundary of
the original mark, so it can replace a right-shore mark vertex. All
vertices retain their chosen original-palette labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d arity : ℕ}
variable {palette : Palette F d}
variable {mark : (Fin arity → Domain d) → F}

/-- The one-letter actual resource used for copied-mark powers. -/
def ActualCopiedMarkDiagonal.powerResources
    (seed : ActualCopiedMarkDiagonal palette mark) :
    ActualSquareWordResources palette arity Unit where
  generator _ := seed.actual

/-- Cap an actual copied-mark word by an actual uniform effect. Its
remaining boundary has the same one-shore type as the original mark. -/
def ActualCopiedMarkDiagonal.powerEffectCode
    (seed : ActualCopiedMarkDiagonal palette mark)
    (uniform : ActualMarkEffect palette
      (fun _ : Fin arity → Domain d => (1 : F)))
    (markers : List Unit) : OrderedGadget F d (arity + 0) :=
  ((seed.powerResources).word markers).val.rectangularVerticalCompose
    uniform.code

/-- A chosen original-palette certificate for the uniform cap. -/
noncomputable def ActualMarkEffect.uniformCertificate
    (uniform : ActualMarkEffect palette
      (fun _ : Fin arity → Domain d => (1 : F))) :
    {cert : PaletteFlagGadget palette uniform.code // cert.IsStandard} := by
  let witness := uniform.actual.2
  exact ⟨Classical.choose witness, Classical.choose_spec witness⟩

/-- The composed effect keeps the chosen labels of the physical word
and the chosen labels of the uniform cap, in that vertex order. -/
noncomputable def ActualCopiedMarkDiagonal.powerEffectCertificate
    (seed : ActualCopiedMarkDiagonal palette mark)
    (uniform : ActualMarkEffect palette
      (fun _ : Fin arity → Domain d => (1 : F)))
    (markers : List Unit) :
    {cert : PaletteFlagGadget palette
      (seed.powerEffectCode uniform markers) // cert.IsStandard} := by
  let wordCert := (seed.powerResources).wordCertificate markers
  let capCert := uniform.uniformCertificate
  exact ⟨wordCert.val.rectangularVerticalCompose capCert.val
      wordCert.property capCert.property,
    PaletteFlagGadget.rectangularVerticalCompose_isStandard
      wordCert.val capCert.val wordCert.property capCert.property⟩

/-- A source-paid raw-shape and chosen-label printer for the pure
powered effect. The source is the physically framed marker list. -/
noncomputable def ActualCopiedMarkDiagonal.powerEffectMetadataProgram
    (seed : ActualCopiedMarkDiagonal palette mark)
    (uniform : ActualMarkEffect palette
      (fun _ : Fin arity → Domain d => (1 : F)))
    (signatureEncoding :
      (n : ℕ) → BitEncoding (Signature F d n)) :
    Program (List Unit) (RawShapeCode × List (List Bool))
      (listBitEncoding unitBitEncoding)
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)) := by
  let source := listBitEncoding unitBitEncoding
  let code := closedLabelledRawBackedBitEncoding
  let word := actualSquarePaletteLabelledProgram
    (seed.powerResources) unitBitEncoding signatureEncoding
  let cap := constant source code
    uniform.uniformCertificate.val.labelledCode
  let widths := constant source
    (prodBitEncoding natBitEncoding natBitEncoding) (arity, arity)
  exact paletteLabelRectangularComposeUniformProgram.comp
    ((word.fanout cap).fanout widths)

/-- The power effect metadata program writes the raw label words of the power effect certificate. -/
@[simp] theorem ActualCopiedMarkDiagonal.powerEffectMetadataProgram_run
    (seed : ActualCopiedMarkDiagonal palette mark)
    (uniform : ActualMarkEffect palette
      (fun _ : Fin arity → Domain d => (1 : F)))
    (signatureEncoding :
      (n : ℕ) → BitEncoding (Signature F d n))
    (markers : List Unit) :
    (seed.powerEffectMetadataProgram uniform signatureEncoding).run
        markers =
      paletteLabelRawWords
        (seed.powerEffectCertificate uniform markers).val.labelledCode := by
  change paletteLabelRectangularComposeUniformProgram.run
      ((((seed.powerResources).wordCertificate markers).val.labelledCode,
        uniform.uniformCertificate.val.labelledCode), (arity, arity)) = _
  exact paletteLabelRectangularComposeUniformProgram_actual_run
    ((seed.powerResources).wordCertificate markers).val
    uniform.uniformCertificate.val
    ((seed.powerResources).wordCertificate markers).property
    uniform.uniformCertificate.property

/-- The public printer emits the complete original-palette labels
and geometry of the pure-boundary powered mark in polynomial time. -/
noncomputable def ActualCopiedMarkDiagonal.powerEffectLabelledProgram
    (seed : ActualCopiedMarkDiagonal palette mark)
    (uniform : ActualMarkEffect palette
      (fun _ : Fin arity → Domain d => (1 : F)))
    (signatureEncoding :
      (n : ℕ) → BitEncoding (Signature F d n)) :
    Program (List Unit) (LabelledCode (fun _ => Bool × ℕ))
      (listBitEncoding unitBitEncoding)
      closedLabelledRawBackedBitEncoding where
  run markers :=
    (seed.powerEffectCertificate uniform markers).val.labelledCode
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (rawFunction := (seed.powerEffectMetadataProgram uniform
        signatureEncoding).run)
      (function := fun markers =>
        (seed.powerEffectCertificate uniform markers).val.labelledCode)
      (fun _ => rfl)
      (by
        intro markers
        rw [seed.powerEffectMetadataProgram_run uniform signatureEncoding]
        exact paletteLabelRawWords_encode _)
      (seed.powerEffectMetadataProgram uniform
        signatureEncoding).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := id)
      (rawFunction := (seed.powerEffectMetadataProgram uniform
        signatureEncoding).run)
      (function := fun markers =>
        (seed.powerEffectCertificate uniform markers).val.labelledCode)
      (fun _ => rfl)
      (by
        intro markers
        rw [seed.powerEffectMetadataProgram_run uniform signatureEncoding]
        exact paletteLabelRawWords_encode _)
      (seed.powerEffectMetadataProgram uniform
        signatureEncoding).polytime

/-- The power effect labelled program writes the labelled code of the power effect certificate. -/
@[simp] theorem ActualCopiedMarkDiagonal.powerEffectLabelledProgram_run
    (seed : ActualCopiedMarkDiagonal palette mark)
    (uniform : ActualMarkEffect palette
      (fun _ : Fin arity → Domain d => (1 : F)))
    (signatureEncoding :
      (n : ℕ) → BitEncoding (Signature F d n))
    (markers : List Unit) :
    (seed.powerEffectLabelledProgram uniform signatureEncoding).run
        markers =
      (seed.powerEffectCertificate uniform markers).val.labelledCode := rfl

end SymPlGH.Bridge
