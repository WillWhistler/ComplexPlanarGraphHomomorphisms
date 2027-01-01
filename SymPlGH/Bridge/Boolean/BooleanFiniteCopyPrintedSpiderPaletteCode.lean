module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpiderLabelProgram
public import SymPlGH.Bridge.Challenge.ChallengeClosedLabelled
public import SymPlGH.Complexity.Structured.FinitePiPermutation
public import SymPlGH.Complexity.EncodingTransport

/-!
# Costed palette-labelled code of the printed copy spider

The source-paid actual-gadget writer and the source-paid chosen-label
writer print the two fields of one complete palette-labelled code.
Exact byte equality transports their combined standard TM2 to the
actual planar certificate's labelled code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity))

abbrev BooleanFiniteCopyPrintedSpiderPaletteCode.Label := Bool × ℕ
open BooleanFiniteCopyPrintedSpiderPaletteCode
abbrev BooleanFiniteCopyPrintedSpiderPaletteCode.LabelEncoding :=
  prodBitEncoding boolBitEncoding natBitEncoding
abbrev BooleanFiniteCopyPrintedSpiderPaletteCode.LabelRows := listBitEncoding LabelEncoding

/-- The raw-backed actual gadget word has its shape as the first
self-delimiting field. -/
noncomputable def positiveAnyWidthGadgetShapeProgram :
    Program (PositiveAnyWidthGadget K 2) ShapeCode
      (positiveAnyWidthGadgetBitEncoding signatureEncoding)
      ShapeCode.rawBackedBitEncoding := by
  let shape := ShapeCode.rawBackedBitEncoding
  let raw := projectFirst shape bitstringEncoding
  let fields := fun host : PositiveAnyWidthGadget K 2 =>
    (host.val.2.shape,
      (finitePiBitEncoding (fun vertex :
        Fin host.val.2.shape.vertexCount =>
          signatureEncoding (host.val.2.shape.arity vertex))).encode
            host.val.2.signature)
  exact {
    run := fun host => host.val.2.shape
    outputSize := PolynomialOutputSize.transport_encoding
      fields (fun host => host.val.2.shape)
      (by intro host; rfl) (by intro host; rfl)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      fields (fun host => host.val.2.shape)
      (by intro host; rfl) (by intro host; rfl)
      raw.polytime }

omit [Field K] in
/-- The gadget shape program returns the shape of the gadget. -/
@[simp] theorem positiveAnyWidthGadgetShapeProgram_run
    (host : PositiveAnyWidthGadget K 2) :
    (positiveAnyWidthGadgetShapeProgram signatureEncoding).run host =
      host.val.2.shape := rfl

/-- The two source-paid writers produce a shape and its exact chosen
palette-label row from the same physical unary degree. -/
noncomputable def unaryPrintedCopyLabelledFieldsProgram :
    Program ℕ (ShapeCode × List Label)
      unaryNatBitEncoding
      (prodBitEncoding ShapeCode.rawBackedBitEncoding LabelRows) :=
  ((positiveAnyWidthGadgetShapeProgram signatureEncoding).comp
    (unaryPrintedSpiderProgram palette resource signatureEncoding)).fanout
      (unaryPrintedCopyLabelsProgram palette resource)

/-- The labelled fields program writes the fields of the printed copy spider. -/
@[simp] theorem unaryPrintedCopyLabelledFieldsProgram_run
    (degree : ℕ) :
    (unaryPrintedCopyLabelledFieldsProgram palette resource
      signatureEncoding).run degree =
      ((printedCopySpider palette resource degree).gadget.shape,
        List.ofFn
          (printedCopySpider palette resource degree).cert.labels) := by
  rw [unaryPrintedCopyLabelledFieldsProgram]
  simp only [Program.fanout_run, Program.comp_run,
    positiveAnyWidthGadgetShapeProgram_run,
    unaryPrintedSpiderProgram_run,
    unaryPrintedCopyLabelsProgram_run]
  rfl

/-- The chosen actual palette certificate supplies this concrete
labelled code at every degree. -/
noncomputable def printedCopyPaletteCode (degree : ℕ) :
    LabelledCode (fun _ => Bool × ℕ) :=
  (printedCopySpider palette resource degree).cert.labelledCode

/-- The source-paid field packet and the actual palette-labelled code
have identical complete raw-backed bytes. -/
theorem unaryPrintedCopyLabelledFields_encode
    (degree : ℕ) :
    (prodBitEncoding ShapeCode.rawBackedBitEncoding LabelRows).encode
        ((unaryPrintedCopyLabelledFieldsProgram palette resource
          signatureEncoding).run degree) =
      (LabelledCode.rawBackedBitEncoding
        closedVertexLabelEncoding).encode
        (printedCopyPaletteCode palette resource degree) := by
  rw [unaryPrintedCopyLabelledFieldsProgram_run]
  let diagram := printedCopySpider palette resource degree
  change (prodBitEncoding ShapeCode.rawBackedBitEncoding
      LabelRows).encode
        (diagram.gadget.shape, List.ofFn diagram.cert.labels) =
    (prodBitEncoding ShapeCode.rawBackedBitEncoding
      bitstringEncoding).encode
        (diagram.gadget.shape,
          (homogeneousFinitePiEncoding LabelEncoding
            diagram.gadget.shape.vertexCount).encode
              diagram.cert.labels)
  rw [homogeneousFinitePi_encode_eq_list]
  rfl

/-- A standard-TM2 printer for the complete palette-labelled
replacement word, uniformly across all unary copy degrees. -/
noncomputable def unaryPrintedCopyPaletteCodeProgram :
    Program ℕ (LabelledCode (fun _ => Bool × ℕ))
      unaryNatBitEncoding
      (LabelledCode.rawBackedBitEncoding
        closedVertexLabelEncoding) where
  run := printedCopyPaletteCode palette resource
  outputSize := PolynomialOutputSize.transport_encoding
    id (printedCopyPaletteCode palette resource)
    (fun _ => rfl)
    (unaryPrintedCopyLabelledFields_encode
      palette resource signatureEncoding)
    (unaryPrintedCopyLabelledFieldsProgram palette resource
      signatureEncoding).outputSize
  polytime := PolytimeComputable.transport_encoding
    id (printedCopyPaletteCode palette resource)
    (fun _ => rfl)
    (unaryPrintedCopyLabelledFields_encode
      palette resource signatureEncoding)
    (unaryPrintedCopyLabelledFieldsProgram palette resource
      signatureEncoding).polytime

/-- The printed copy palette code program writes the palette code of the printed spider. -/
@[simp] theorem unaryPrintedCopyPaletteCodeProgram_run
    (degree : ℕ) :
    (unaryPrintedCopyPaletteCodeProgram palette resource
      signatureEncoding).run degree =
      printedCopyPaletteCode palette resource degree := rfl

end SymPlGH.Bridge
