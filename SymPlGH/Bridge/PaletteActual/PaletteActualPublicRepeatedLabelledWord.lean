module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedChosenFold
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctLabelBytes
public import SymPlGH.Bridge.PaletteActual.PaletteActualWordLabelledOfficial

/-!
# Matching source-paid labels for the closed repeated CSP word

The public label-byte TM2 prints exactly the chosen certificate of
the source-paid folded and closed physical gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The polynomial-time program sending `source` to `(listBitEncoding bitstringEncoding).encode
    ((R.publicRepeatedWholeLabelWordsProgram P).run source)`. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedWholeLabelBytesProgram
    {d : ℕ} (P : Presentation d)
    {L : Problem.WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedInstanceInput L) (List Bool)
      (publicRepeatedInstanceInputBitEncoding L)
      bitstringEncoding :=
  (encodedWordProgram (listBitEncoding bitstringEncoding)).comp
    (R.publicRepeatedWholeLabelWordsProgram P)

/-- The label bytes program encodes the label words of the repeated source. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedWholeLabelBytesProgram_run
    {d : ℕ} (P : Presentation d)
    {L : Problem.WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedWholeLabelBytesProgram P).run source =
      (listBitEncoding bitstringEncoding).encode
        ((R.publicRepeatedWholeLabelWordsProgram P).run source) := rfl

private theorem castRepeatedClosedCert_labelWords
    {d : ℕ} {P : Presentation d}
    {first second : OrderedGadget P.K d 0}
    (h : first = second)
    (cert : PaletteFlagGadget P.palette second) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (h.symm ▸ cert).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  cases h
  rfl

/-- The costed bytes match a certificate of the actual closed word,
including the empty word and all nullary constraints. -/
theorem FixedActualCSPRoutingResources.publicRepeatedLabelledWord_matches
    {d : ℕ} (P : Presentation d)
    {L : Problem.WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    let word :=
      (((R.repeatedSourceCapProgram signatureEncoding).run source,
          (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
            signatureEncoding).run source.val.variableCount),
        (R.publicRepeatedFactorRowProgram P
          signatureEncoding).run source)
    ∃ cert : PaletteFlagGadget P.palette
        (actualWordClosedResult P signatureEncoding word).val,
      (R.publicRepeatedWholeLabelBytesProgram P).run source =
        (closedActualLabelEncoding P
          (actualWordClosedResult P signatureEncoding word)).encode
            cert.labels := by
  dsimp only
  obtain ⟨product, hfold, hlabels⟩ :=
    R.exists_publicRepeatedChosenFold P signatureEncoding source
  let word :=
    (((R.repeatedSourceCapProgram signatureEncoding).run source,
        (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
          signatureEncoding).run source.val.variableCount),
      (R.publicRepeatedFactorRowProgram P signatureEncoding).run source)
  let closed := actualWordClosedResult P signatureEncoding word
  have hclosed : closed.val =
      product.actual.val.traceAll source.val.variableCount := by
    change ((actualPaletteTraceAllProgram P.palette
      signatureEncoding).run
        ((actualPaletteAnyWidthWordCappedFoldProgram P.palette
          signatureEncoding).run word).2).val = _
    rw [hfold, actualPaletteTraceAllProgram_run_val]
    rfl
  let certTrace := product.certificate.traceAll
    source.val.variableCount product.standard
  let cert : PaletteFlagGadget P.palette closed.val :=
    hclosed.symm ▸ certTrace
  refine ⟨cert, ?_⟩
  rw [R.publicRepeatedWholeLabelBytesProgram_run]
  change (listBitEncoding bitstringEncoding).encode
      ((R.publicRepeatedWholeLabelWordsProgram P).run source) =
    (listBitEncoding bitstringEncoding).encode
      (LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode)
  congr 1
  rw [castRepeatedClosedCert_labelWords hclosed certTrace,
    PaletteFlagGadget.traceAll_labelWords]
  exact hlabels.symm

end SymPlGH.Bridge
