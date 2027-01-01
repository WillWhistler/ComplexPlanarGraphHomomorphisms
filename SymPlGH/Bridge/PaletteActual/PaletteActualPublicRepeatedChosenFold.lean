module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedWholeChosenRow
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedSourcePaidTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctChosenFold

/-!
# Chosen labels through the source-paid repeated-instance fold

The unary source cap covers every physical prefix. The capped fold
therefore reaches the chosen chronological product, with exactly the
whole-instance source-paid label row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The capped fold of the repeated factor row, started from the identity, returns the cap together
    with a chosen operator whose label words are the whole label words of the source. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedChosenFold
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    let cap := (R.repeatedSourceCapProgram signatureEncoding).run source
    ∃ product : ChosenActualFixedWidthOperator P.palette
        source.val.variableCount,
      (actualPaletteAnyWidthWordCappedFoldProgram P.palette
        signatureEncoding).run
          ((cap,
              (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
                signatureEncoding).run source.val.variableCount),
            (R.publicRepeatedFactorRowProgram P
              signatureEncoding).run source) =
        (cap, product.actual.asAnyWidth) ∧
      product.labelWords =
        (R.publicRepeatedWholeLabelWordsProgram P).run source := by
  dsimp only
  obtain ⟨entries, hentries, hlabels⟩ :=
    R.exists_publicRepeatedChosenRow P signatureEncoding source
  let initial := chosenActualPaletteIdentity P.palette
    source.val.variableCount
  let product := ChosenActualFixedWidthOperator.word initial entries
  let cap := (R.repeatedSourceCapProgram signatureEncoding).run source
  refine ⟨product, ?_, ?_⟩
  · have hprefix : ∀ consumed remaining,
        (entries.map fun entry => entry.actual.asAnyWidth) =
          consumed ++ remaining →
        (actualPaletteAnyWidthOperatorBitEncoding P.palette
          signatureEncoding).size
          (stateAfter (actualPaletteAnyWidthWordStepProgram P.palette
            signatureEncoding).run initial.actual.asAnyWidth consumed) ≤
          cap := by
      intro consumed remaining hsplit
      have hid := actualPaletteFixedWidthIdentity_program P.palette
        signatureEncoding source.val.variableCount
      have hcover := R.repeatedSourceCap_covers P signatureEncoding source
        consumed remaining (hentries.symm.trans hsplit)
      rw [hid] at hcover
      exact hcover
    have hfold := actualPaletteAnyWidthWordCappedFoldProgram_run_of_prefixBound
      P.palette signatureEncoding cap initial.actual.asAnyWidth
      (entries.map fun entry => entry.actual.asAnyWidth) hprefix
    have hword := ChosenActualFixedWidthOperator.word_actual
      signatureEncoding initial entries
    rw [← hentries]
    have hid := actualPaletteFixedWidthIdentity_program P.palette
      signatureEncoding source.val.variableCount
    rw [hid]
    change (actualPaletteAnyWidthWordCappedFoldProgram P.palette
      signatureEncoding).run
        ((cap, initial.actual.asAnyWidth),
          (entries.map fun entry => entry.actual.asAnyWidth)) =
      (cap, product.actual.asAnyWidth)
    rw [hfold]
    congr 1
    exact hword.symm
  · rw [ChosenActualFixedWidthOperator.word_labelWords,
      chosenActualPaletteIdentity_labelWords, List.nil_append]
    exact hlabels

end SymPlGH.Bridge
