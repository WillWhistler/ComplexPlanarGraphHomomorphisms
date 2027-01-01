module

public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid left-gate templates from face rows

In the fixed face-gauge language, a face label `i` has left-gate
label `faceCount + i`. A template retains the face row's host scope.
The conversion operates on the literal framed raw-row list.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev NumericFaceGaugeLeftTemplatesProgram.N := natBitEncoding
open NumericFaceGaugeLeftTemplatesProgram
abbrev NumericFaceGaugeLeftTemplatesProgram.LN := listBitEncoding N
abbrev NumericFaceGaugeLeftTemplatesProgram.PairEncoding := prodBitEncoding N LN

/-- Read the encoded fields of a raw constraint without changing its
serialized bytes. -/
noncomputable def NumericFaceGaugeLeftTemplatesProgram.rawConstraintFieldsProgram :
    Program RawConstraint RawConstraint.Serialised
      RawConstraint.bitEncoding PairEncoding := by
  let source := Program.identity RawConstraint.bitEncoding
  exact {
    run := RawConstraint.serialise
    outputSize := PolynomialOutputSize.transport_encoding
      (rawInputEncoding := RawConstraint.bitEncoding)
      (rawOutputEncoding := RawConstraint.bitEncoding)
      (inputEncoding := RawConstraint.bitEncoding)
      (outputEncoding := PairEncoding)
      (rawFunction := source.run)
      id RawConstraint.serialise
      (fun _ => rfl) (fun _ => rfl) source.outputSize
    polytime := PolytimeComputable.transport_encoding
      (rawInputEncoding := RawConstraint.bitEncoding)
      (rawOutputEncoding := RawConstraint.bitEncoding)
      (inputEncoding := RawConstraint.bitEncoding)
      (outputEncoding := PairEncoding)
      (rawFunction := source.run)
      id RawConstraint.serialise
      (fun _ => rfl) (fun _ => rfl) source.polytime }

/-- Convert one face row to the matching left-gate template. -/
noncomputable def numericFaceGaugeLeftTemplateFromRowProgram
    (faceCount : ℕ) :
    Program RawConstraint (ℕ × List ℕ)
      RawConstraint.bitEncoding PairEncoding := by
  let labels : Program _ _ RawConstraint.bitEncoding N :=
    (projectFirst N LN).comp rawConstraintFieldsProgram
  let scopes : Program _ _ RawConstraint.bitEncoding LN :=
    (projectSecond N LN).comp rawConstraintFieldsProgram
  let count : Program _ _ RawConstraint.bitEncoding N :=
    constant RawConstraint.bitEncoding N faceCount
  exact (add.comp (count.fanout labels)).fanout scopes

/-- Running `numericFaceGaugeLeftTemplateFromRowProgram` on `row` returns `(faceCount + row.label,
    row.scope)`. -/
@[simp] theorem numericFaceGaugeLeftTemplateFromRowProgram_run
    (faceCount : ℕ) (row : RawConstraint) :
    (numericFaceGaugeLeftTemplateFromRowProgram faceCount).run row =
      (faceCount + row.label, row.scope) :=
  rfl

/-- Convert every framed face row to its matching gate template. -/
noncomputable def numericFaceGaugeLeftTemplatesProgram
    (faceCount : ℕ) :
    Program (List RawConstraint) (List (ℕ × List ℕ))
      (listBitEncoding RawConstraint.bitEncoding)
      (listBitEncoding PairEncoding) :=
  mapFramedList (numericFaceGaugeLeftTemplateFromRowProgram faceCount)

/-- The left templates program offsets each label by the face count. -/
@[simp] theorem numericFaceGaugeLeftTemplatesProgram_run
    (faceCount : ℕ) (rows : List RawConstraint) :
    (numericFaceGaugeLeftTemplatesProgram faceCount).run rows =
      rows.map (fun row => (faceCount + row.label, row.scope)) := by
  simp [numericFaceGaugeLeftTemplatesProgram]

end SymPlGH.Source
