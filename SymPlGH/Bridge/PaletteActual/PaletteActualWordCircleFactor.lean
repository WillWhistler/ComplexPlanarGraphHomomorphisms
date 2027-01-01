module

public import SymPlGH.Bridge.PaletteActual.PaletteActualWordLabelledOfficial
public import SymPlGH.Bridge.Gadget.GadgetCircleExtractor
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Source-paid free-circle factor of an actual word trace

The physical word may contain a binary-encoded free-circle count much
larger than its bit length. A unary budget is therefore part of this
source. Its erased certificate bounds the circle count of the computed
closed result. The machine projects that count from the actual closed
code, takes exactly that many budget markers, and computes the exact
fixed-field factor. No assumption that `d` is nonzero is needed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A physical word, its matching terminal palette-label row, and a
source-paid unary upper bound on the free circles. -/
abbrev CircleBoundedActualWordSource
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :=
  { pair : LabelledActualWordSource P signatureEncoding × List Unit //
    (actualWordClosedResult P signatureEncoding pair.1.val.1).val.shape.circles ≤
      pair.2.length }

/-- The bit encoding of `CircleBoundedActualWordSource P signatureEncoding`. -/
noncomputable def circleBoundedActualWordSourceBitEncoding
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    BitEncoding (CircleBoundedActualWordSource P signatureEncoding) :=
  BitEncoding.restrict
    (prodBitEncoding
      (labelledActualWordSourceBitEncoding P signatureEncoding)
      (listBitEncoding unitBitEncoding)) _

/-- Read the binary free-circle count from the computed closed actual
word, using the costed fold, trace and shape projection. -/
noncomputable def labelledActualWordCircleCountProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (LabelledActualWordSource P signatureEncoding) ℕ
      (labelledActualWordSourceBitEncoding P signatureEncoding)
      natBitEncoding := by
  let raw : Program (ClosedPaletteCode P) ℕ
      (closedPaletteCodeRawBackedBitEncoding P)
      natBitEncoding := by
    refine {
      run := fun code => code.val.shape.circles
      outputSize := ?_
      polytime := ?_ }
    · exact PolynomialOutputSize.transport_encoding
        Subtype.val
        (fun code : ClosedPaletteCode P => code.val.shape.circles)
        (fun _ => rfl) (fun _ => rfl)
        closedLabelledCirclesProgram.outputSize
    · exact PolytimeComputable.transport_encoding
        Subtype.val
        (fun code : ClosedPaletteCode P => code.val.shape.circles)
        (fun _ => rfl) (fun _ => rfl)
        closedLabelledCirclesProgram.polytime
  exact raw.comp
    ((labelledActualClosedCodeProgram P signatureEncoding).comp
      (labelledActualWordClosedSourceProgram P signatureEncoding))

/-- The circle count program returns the circles of the closed result. -/
@[simp] theorem labelledActualWordCircleCountProgram_run
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : LabelledActualWordSource P signatureEncoding) :
    (labelledActualWordCircleCountProgram P signatureEncoding).run source =
      (actualWordClosedResult P signatureEncoding source.val.1).val.shape.circles := by
  rfl

/-- Exactly one physical marker per circle, cut from the public unary
budget. -/
noncomputable def circleBoundedActualWordMarkersProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (CircleBoundedActualWordSource P signatureEncoding)
      (List Unit)
      (circleBoundedActualWordSourceBitEncoding P signatureEncoding)
      (listBitEncoding unitBitEncoding) := by
  let A := labelledActualWordSourceBitEncoding P signatureEncoding
  let U := listBitEncoding unitBitEncoding
  let pair := (labelledActualWordCircleCountProgram P signatureEncoding).comp
    (projectFirst A U)
  let markers := projectSecond A U
  exact (takeFramedList unitBitEncoding).comp
    ((pair.fanout markers).restrictInput)

/-- The markers program lists one marker per circle. -/
theorem circleBoundedActualWordMarkersProgram_length
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : CircleBoundedActualWordSource P signatureEncoding) :
    ((circleBoundedActualWordMarkersProgram P signatureEncoding).run source).length =
      (actualWordClosedResult P signatureEncoding
        source.val.1.val.1).val.shape.circles := by
  change (source.val.2.take
    (actualWordClosedResult P signatureEncoding
      source.val.1.val.1).val.shape.circles).length = _
  rw [List.length_take]
  exact min_eq_left source.property

/-- Exact loop factor from fixed-field multiplication of the
source-paid marker list; valid also when the loop value is zero. -/
noncomputable def circleBoundedActualWordFactorProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (CircleBoundedActualWordSource P signatureEncoding) P.K
      (circleBoundedActualWordSourceBitEncoding P signatureEncoding)
      (valueBitEncoding P) := by
  let A := circleBoundedActualWordSourceBitEncoding P signatureEncoding
  let base := constant A P.bitEncoding (d : P.K)
  let power := P.fieldPowerMarkersProgram.comp
    (base.fanout (circleBoundedActualWordMarkersProgram P signatureEncoding))
  exact (presentation_value_encoding_adapters P).toStatementProgram.comp power

/-- The circle factor program computes the circle factor of a word boundary. -/
@[simp] theorem circleBoundedActualWordFactorProgram_run
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : CircleBoundedActualWordSource P signatureEncoding) :
    (circleBoundedActualWordFactorProgram P signatureEncoding).run source =
      (d : P.K) ^
        (actualWordClosedResult P signatureEncoding
          source.val.1.val.1).val.shape.circles := by
  simp [circleBoundedActualWordFactorProgram,
    ValueEncodingAdapters.toStatementProgram,
    circleBoundedActualWordMarkersProgram_length]

end SymPlGH.Bridge
