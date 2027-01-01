module

public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeRowsProgram
public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeBaseMarkersProgram
public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeRootPinProgram
public import SymPlGH.Source.Numeric.NumericFaceGaugeLeftTemplatesProgram
public import SymPlGH.Source.Numeric.NumericFaceGaugeWholeAssemblyProgram

/-!
# Composed physical face-gauge instance printer

The input supplies public map tables, fixed-language face labels, a
dual-root face identifier and signed-charge requests. The program
prints physical face rows, base-variable markers, a root pin and gate
templates, then invokes the checked signed-packet assembler. Each
stage is a standard-TM2 program under its explicit framed encoding.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev NumericPhysicalFaceGaugeWholeProgram.N := natBitEncoding
open NumericPhysicalFaceGaugeWholeProgram
abbrev NumericPhysicalFaceGaugeWholeProgram.LN := listBitEncoding N
abbrev NumericPhysicalFaceGaugeWholeProgram.U := unitBitEncoding
abbrev NumericPhysicalFaceGaugeWholeProgram.LU := listBitEncoding U
abbrev NumericPhysicalFaceGaugeWholeProgram.Row := RawConstraint.bitEncoding
abbrev NumericPhysicalFaceGaugeWholeProgram.Rows := listBitEncoding Row
abbrev NumericPhysicalFaceGaugeWholeProgram.Template := prodBitEncoding N LN
abbrev NumericPhysicalFaceGaugeWholeProgram.Templates := listBitEncoding Template
abbrev NumericPhysicalFaceGaugeWholeProgram.Letter := prodBitEncoding N boolBitEncoding
abbrev NumericPhysicalFaceGaugeWholeProgram.Word := listBitEncoding Letter
abbrev NumericPhysicalFaceGaugeWholeProgram.Request := prodBitEncoding (prodBitEncoding N N) Word
abbrev NumericPhysicalFaceGaugeWholeProgram.Requests := listBitEncoding Request
abbrev NumericPhysicalFaceGaugeWholeProgram.SourceInput := ((List ℕ × List ℕ) × ℕ) × List ℕ
abbrev NumericPhysicalFaceGaugeWholeProgram.SourceEncoding :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding LN LN) N) LN
abbrev NumericPhysicalFaceGaugeWholeProgram.Input :=
  (SourceInput × List ℕ) ×
    (ℕ × List ((ℕ × ℕ) × List (ℕ × Bool)))
abbrev NumericPhysicalFaceGaugeWholeProgram.InputEncoding :=
  prodBitEncoding (prodBitEncoding SourceEncoding LN)
    (prodBitEncoding N Requests)

/-- Compose physical row, marker, pin, template and packet printers
under one standard-TM2 input encoding. -/
noncomputable def numericPhysicalFaceGaugeWholeProgram
    (faceCount : ℕ) :
    Program Input RawInstance InputEncoding
      RawInstance.complexityBitEncoding := by
  let sourceLabels : Program _ _ InputEncoding
      (prodBitEncoding SourceEncoding LN) :=
    projectFirst (prodBitEncoding SourceEncoding LN)
      (prodBitEncoding N Requests)
  let rootRequests : Program _ _ InputEncoding
      (prodBitEncoding N Requests) :=
    projectSecond (prodBitEncoding SourceEncoding LN)
      (prodBitEncoding N Requests)
  let source : Program _ _ InputEncoding SourceEncoding :=
    (projectFirst SourceEncoding LN).comp sourceLabels
  let dualRoot : Program _ _ InputEncoding N :=
    (projectFirst N Requests).comp rootRequests
  let requests : Program _ _ InputEncoding Requests :=
    (projectSecond N Requests).comp rootRequests
  let faceRows : Program _ _ InputEncoding Rows :=
    numericPhysicalFaceGaugeRowsProgram.comp sourceLabels
  let markers : Program _ _ InputEncoding LU :=
    numericPhysicalFaceGaugeBaseMarkersProgram.comp source
  let rootPin : Program _ _ InputEncoding Row :=
    (numericPhysicalFaceGaugeRootPinProgram
      (faceGaugeIdentityPinLabel faceCount).val).comp
        (source.fanout dualRoot)
  let templates : Program _ _ InputEncoding Templates :=
    (numericFaceGaugeLeftTemplatesProgram faceCount).comp
      faceRows
  let equalityLabel : Program _ _ InputEncoding N :=
    constant InputEncoding N
      (faceGaugeEqualityLabel faceCount).val
  let baseRows : Program _ _ InputEncoding
      (prodBitEncoding Rows Row) :=
    faceRows.fanout rootPin
  let packetFields : Program _ _ InputEncoding
      (prodBitEncoding (prodBitEncoding Templates N) Requests) :=
    (templates.fanout equalityLabel).fanout requests
  let packetInput : Program _ _ InputEncoding
      (prodBitEncoding LU
        (prodBitEncoding (prodBitEncoding Templates N) Requests)) :=
    markers.fanout packetFields
  exact numericFaceGaugeWholeUnaryProgram.comp
    (baseRows.fanout packetInput)

/-- The whole face gauge program runs the unary whole program on the face rows, the root pin, the
    base markers, the left templates with the equality label, and the charge requests. -/
@[simp] theorem numericPhysicalFaceGaugeWholeProgram_run
    (faceCount : ℕ)
    (source : SourceInput) (labels : List ℕ)
    (dualRoot : ℕ)
    (requests : List ((ℕ × ℕ) × List (ℕ × Bool))) :
    (numericPhysicalFaceGaugeWholeProgram faceCount).run
      ((source, labels), (dualRoot, requests)) =
    numericFaceGaugeWholeUnaryProgram.run
      ((numericPhysicalFaceGaugeRowsProgram.run
          (source, labels),
        (numericPhysicalFaceGaugeRootPinProgram
          (faceGaugeIdentityPinLabel faceCount).val).run
          (source, dualRoot)),
       (numericPhysicalFaceGaugeBaseMarkersProgram.run
          source,
        (((numericFaceGaugeLeftTemplatesProgram faceCount).run
            (numericPhysicalFaceGaugeRowsProgram.run
              (source, labels)),
          (faceGaugeEqualityLabel faceCount).val),
          requests))) :=
  rfl

end SymPlGH.Source
