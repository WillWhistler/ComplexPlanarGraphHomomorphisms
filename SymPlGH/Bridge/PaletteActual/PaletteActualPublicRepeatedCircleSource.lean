module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedCircleBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedExactScalarTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualWordCircleBoundedPairProgram

/-!
# Circle-bounded official word for unrestricted repeated CSP

The same unary source cap pays for the computed closed gadget's free
circles and supplies an exact marker list to the recovery machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 4096

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The closed result of the capped repeated factor word has at most as many circles as there are
    circle markers. -/
theorem FixedActualCSPRoutingResources.publicRepeatedCircleBoundedWord_valid
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (actualWordClosedResult P signatureEncoding
      (((R.repeatedSourceCapProgram signatureEncoding).run source,
          (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
            signatureEncoding).run source.val.variableCount),
        (R.publicRepeatedFactorRowProgram P
          signatureEncoding).run source)).val.shape.circles ≤
      ((R.publicRepeatedCircleMarkersProgram P
        signatureEncoding).run source).length := by
  obtain ⟨product, hfold, _⟩ :=
    R.exists_publicRepeatedChosenFold P signatureEncoding source
  rw [R.publicRepeatedCircleMarkersProgram_length]
  unfold actualWordClosedResult
  rw [hfold]
  exact R.publicRepeatedSourcePaidTrace_circles_le
    P signatureEncoding source product.actual hfold

/-- The closed result of the labelled word of a repeated source has at most as many circles as
    there are circle markers. -/
theorem FixedActualCSPRoutingResources.publicRepeatedCircleBoundedWord_programBound
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (actualWordClosedResult P signatureEncoding
      ((R.publicRepeatedLabelledWordProgram P signatureEncoding).run
        source).val.1).val.shape.circles ≤
      ((R.publicRepeatedCircleMarkersProgram P
        signatureEncoding).run source).length := by
  rw [R.publicRepeatedLabelledWordProgram_run_val]
  exact R.publicRepeatedCircleBoundedWord_valid
    P signatureEncoding source

/-- The program printing the circle-bounded official word of a repeated CSP instance. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedCircleBoundedWordProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L)
      (CircleBoundedActualWordSource P signatureEncoding)
      (publicRepeatedInstanceInputBitEncoding L)
      (circleBoundedActualWordSourceBitEncoding P signatureEncoding) :=
  circleBoundedActualWordPairProgram P signatureEncoding
    (R.publicRepeatedLabelledWordProgram P signatureEncoding)
    (R.publicRepeatedCircleMarkersProgram P signatureEncoding)
    (R.publicRepeatedCircleBoundedWord_programBound P signatureEncoding)

/-- The circle-bounded word program writes the labelled word of a repeated instance. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedCircleBoundedWordProgram_run_val
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    ((R.publicRepeatedCircleBoundedWordProgram P signatureEncoding).run
      source).val =
      ((R.publicRepeatedLabelledWordProgram P signatureEncoding).run
        source,
        (R.publicRepeatedCircleMarkersProgram P
          signatureEncoding).run source) := by
  exact circleBoundedActualWordPairProgram_run_val P signatureEncoding
    (R.publicRepeatedLabelledWordProgram P signatureEncoding)
    (R.publicRepeatedCircleMarkersProgram P signatureEncoding)
    (R.publicRepeatedCircleBoundedWord_programBound P signatureEncoding)
    source

end SymPlGH.Bridge
