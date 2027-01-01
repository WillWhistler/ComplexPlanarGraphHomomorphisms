module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedLabelledWord
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedWordProgram

/-!
# Bare repeated CSP source to an official labelled actual word

The standard TM2 prints the source-paid cap, identity, exact factor
row, and matching terminal palette-label bytes. The certificate of
the labelled source is proof erased.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The program printing the official labelled word of a repeated CSP instance. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedLabelledWordProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L)
      (LabelledActualWordSource P signatureEncoding)
      (publicRepeatedInstanceInputBitEncoding L)
      (labelledActualWordSourceBitEncoding P signatureEncoding) := by
  let word := R.publicRepeatedWordProgram P signatureEncoding
  let labels := R.publicRepeatedWholeLabelBytesProgram P
  let raw := word.fanout labels
  exact raw.certifyOutput (by
    intro source
    exact R.publicRepeatedLabelledWord_matches P
      signatureEncoding source)

/-- The labelled word program writes the labelled word of a repeated instance. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedLabelledWordProgram_run_val
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    ((R.publicRepeatedLabelledWordProgram P
      signatureEncoding).run source).val =
      ((((R.repeatedSourceCapProgram signatureEncoding).run source,
          (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
            signatureEncoding).run source.val.variableCount),
        (R.publicRepeatedFactorRowProgram P signatureEncoding).run source),
        (R.publicRepeatedWholeLabelBytesProgram P).run source) := rfl

/-- The official planar query is costedly constructed from the
unrestricted positive-global-width CSP instance. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedOfficialQueryProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L) (PlaneInput P)
      (publicRepeatedInstanceInputBitEncoding L)
      (planeInputBitEncoding P) :=
  (labelledActualWordOfficialQueryProgram P signatureEncoding).comp
    (R.publicRepeatedLabelledWordProgram P signatureEncoding)

/-- The official query program writes the query of a repeated instance. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedOfficialQueryProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedOfficialQueryProgram P signatureEncoding).run source =
      (labelledActualWordOfficialQueryProgram P signatureEncoding).run
        ((R.publicRepeatedLabelledWordProgram P
          signatureEncoding).run source) := rfl

end SymPlGH.Bridge
