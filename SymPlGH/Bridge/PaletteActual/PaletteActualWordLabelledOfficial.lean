module

public import SymPlGH.Bridge.PaletteActual.PaletteActualClosedLabelOfficial
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedFold
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Official query from a capped actual word and terminal label row

The augmented source contains a unary cap, complete actual initial and
letter codes, and the terminal `(shore,label)` row. The machine runs
the physical capped word fold, closes its output, attaches the source
label row to that very closed gadget, and prints an official planar
query. The erased source certificate states that the labels match the
computed terminal gadget. Exact uncapped word behaviour additionally
requires the usual prefix-cap hypothesis.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable abbrev actualWordSourceEncoding
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :=
  inputEncoding
    (cappedThreadStateEncoding
      (actualPaletteAnyWidthOperatorBitEncoding P.palette
        signatureEncoding))
    (actualPaletteAnyWidthOperatorBitEncoding P.palette
      signatureEncoding)

/-- The actual closed gadget produced by running the source-paid
physical fold and full trace. This is the object whose palette-label
row must be supplied. -/
noncomputable def actualWordClosedResult
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : (ℕ × ActualPaletteAnyWidthOperator P.palette) ×
      List (ActualPaletteAnyWidthOperator P.palette)) :
    ActualPaletteClosedGadget P.palette :=
  (actualPaletteTraceAllProgram P.palette
    signatureEncoding).run
      ((actualPaletteAnyWidthWordCappedFoldProgram P.palette
        signatureEncoding).run input).2

/-- Complete actual word and only its chosen terminal palette-label
bytes. The matching certificate has no encoded payload. -/
abbrev LabelledActualWordSource
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :=
  { source :
      (((ℕ × ActualPaletteAnyWidthOperator P.palette) ×
          List (ActualPaletteAnyWidthOperator P.palette)) ×
        List Bool) //
    ∃ cert : PaletteFlagGadget P.palette
        (actualWordClosedResult P signatureEncoding source.1).val,
      source.2 =
        (closedActualLabelEncoding P
          (actualWordClosedResult P signatureEncoding source.1)).encode
            cert.labels }

/-- The bit encoding of `LabelledActualWordSource P signatureEncoding`. -/
noncomputable def labelledActualWordSourceBitEncoding
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    BitEncoding (LabelledActualWordSource P signatureEncoding) :=
  BitEncoding.restrict
    (prodBitEncoding
      (actualWordSourceEncoding P signatureEncoding)
      bitstringEncoding) _

/-- The closed label source of a capped labelled actual word. -/
noncomputable def LabelledActualWordSource.toClosedLabelSource
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : LabelledActualWordSource P signatureEncoding) :
    LabelledActualClosedSource P :=
  ⟨(actualWordClosedResult P signatureEncoding source.val.1,
      source.val.2), source.property⟩

set_option maxHeartbeats 500000 in
/-- The cap, initial actual word and every letter are read physically;
only the matching terminal labels are copied from the source. -/
noncomputable def labelledActualWordClosedSourceProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (LabelledActualWordSource P signatureEncoding)
      (LabelledActualClosedSource P)
      (labelledActualWordSourceBitEncoding P signatureEncoding)
      (labelledActualClosedSourceBitEncoding P signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding P.palette
    signatureEncoding
  let C := actualWordSourceEncoding P signatureEncoding
  let B := bitstringEncoding
  let getWord := projectFirst C B
  let getLabels := projectSecond C B
  let folded := (actualPaletteAnyWidthWordCappedFoldProgram P.palette
    signatureEncoding).comp getWord
  let closed := (actualPaletteTraceAllProgram P.palette
    signatureEncoding).comp
      ((projectSecond unaryNatBitEncoding A).comp folded)
  let raw := closed.fanout getLabels
  exact {
    run := LabelledActualWordSource.toClosedLabelSource
      P signatureEncoding
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val
      (LabelledActualWordSource.toClosedLabelSource P
        signatureEncoding)
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val
      (LabelledActualWordSource.toClosedLabelSource P
        signatureEncoding)
      (fun _ => rfl) (fun _ => rfl) raw.polytime }

/-- The closed source program computes the closed label source. -/
@[simp] theorem labelledActualWordClosedSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : LabelledActualWordSource P signatureEncoding) :
    (labelledActualWordClosedSourceProgram P
      signatureEncoding).run source =
        source.toClosedLabelSource P signatureEncoding := rfl

/-- Complete source-paid official query writer from the augmented
physical word, with no terminal closed code supplied. -/
noncomputable def labelledActualWordOfficialQueryProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (LabelledActualWordSource P signatureEncoding)
      (PlaneInput P)
      (labelledActualWordSourceBitEncoding P signatureEncoding)
      (planeInputBitEncoding P) :=
  (labelledActualClosedOfficialQueryProgram P
    signatureEncoding).comp
      (labelledActualWordClosedSourceProgram P signatureEncoding)

/-- The official query of a labelled word boundary has the boundary's value. -/
theorem labelledActualWordOfficialQueryProgram_value
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : LabelledActualWordSource P signatureEncoding) :
    (actualWordClosedResult P signatureEncoding source.val.1).val.evaluate
        Fin.elim0 =
      (d : P.K) ^
          (actualWordClosedResult P signatureEncoding
            source.val.1).val.shape.circles *
        holant P.palette
          ((labelledActualWordOfficialQueryProgram P
            signatureEncoding).run source).val := by
  exact labelledActualClosedOfficialQueryProgram_value
    P signatureEncoding
      (source.toClosedLabelSource P signatureEncoding)

end SymPlGH.Bridge
