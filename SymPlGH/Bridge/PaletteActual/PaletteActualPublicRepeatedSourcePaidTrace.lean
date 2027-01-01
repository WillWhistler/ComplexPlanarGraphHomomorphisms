module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedSourceCap
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedInstanceSemanticTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceIdentityTrace

/-!
# Source-paid exact trace for unrestricted repeated-scope CSP

The bare public instance pays for its canonical actual identity,
physical factor row, and complete word-fold cap. The trace equation
retains the exact nonzero route-scalar product, including nullary and
empty constraint cases.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Every prefix of the costed unrestricted factor row fits the
unary cap printed from the original CSP source. -/
theorem FixedActualCSPRoutingResources.repeatedSourceCap_covers
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L)
    (consumed remaining : List (ActualPaletteAnyWidthOperator P.palette))
    (hsplit :
      (R.publicRepeatedFactorRowProgram P signatureEncoding).run source =
        consumed ++ remaining) :
    (actualPaletteAnyWidthOperatorBitEncoding P.palette
      signatureEncoding).size
        (stateAfter
          (actualPaletteAnyWidthWordStepProgram P.palette
            signatureEncoding).run
              ((actualPaletteAnyWidthIdentityProgramRawBacked P.palette
                signatureEncoding).run source.val.variableCount)
              consumed) ≤
      (R.repeatedSourceCapProgram signatureEncoding).run source := by
  obtain ⟨letters, hletters, _, _⟩ :=
    R.exists_publicRepeatedInstanceSemanticWord P signatureEncoding source
  let entries := (List.ofFn letters).map ActualDiagonalWordLetter.gadget
  have hentriesRun : entries.map
      ActualPaletteFixedWidthOperator.asAnyWidth =
        (R.publicRepeatedFactorRowProgram P signatureEncoding).run source := by
    rw [R.publicRepeatedFactorRowProgram_run]
    simpa only [entries, List.map_map, Function.comp_def] using hletters
  have hentries : ∀ entry ∈ entries,
      entry.val.itemCount ≤
        R.repeatedGeneratorCoefficient *
          ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 4 := by
    intro entry hentry
    have hfactor : entry.asAnyWidth ∈
        (R.publicRepeatedFactorRowProgram P signatureEncoding).run source := by
      rw [← hentriesRun]
      exact List.mem_map.mpr ⟨entry, hentry, rfl⟩
    exact R.publicRepeatedFactorRow_itemCount_le
      P signatureEncoding source _ hfactor
  have hentriesLength : entries.length =
      source.val.constraints.length := by
    simp [entries]
  let initial := actualPaletteFixedWidthIdentity P.palette
    source.val.variableCount
  have hinitial : initial.val.itemCount ≤
      4 * source.val.variableCount := by
    change (OrderedGadget.identity P.K d
      source.val.variableCount).itemCount ≤
        4 * source.val.variableCount
    exact (OrderedGadget.identity_itemCount P.K d _).le
  have hword := actualPaletteWordPrefixCap_covers
    P.palette signatureEncoding source.val.variableCount
    (4 * source.val.variableCount)
    (R.repeatedGeneratorCoefficient *
      ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 4)
    initial entries hinitial hentries consumed remaining
    (hentriesRun.trans hsplit)
  have hidentity := actualPaletteFixedWidthIdentity_program
    P.palette signatureEncoding source.val.variableCount
  rw [hidentity]
  rw [hentriesLength] at hword
  exact hword.trans
    (R.repeatedPrefixCap_le_program signatureEncoding source)

end SymPlGH.Bridge
