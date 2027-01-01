module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedOfficialSource
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctCircleBudget

/-!
# Source-paid circle budget for unrestricted repeated CSP

The same unary cap that pays for physical word prefixes also bounds
the final free-circle count. This uses actual structural item counts,
so a binary circle counter cannot hide unary recovery work.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 4096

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

/-- The exact folded product has at most the identity size plus the
sum of source-paid quartic bounds for each literal factor. -/
theorem FixedActualCSPRoutingResources.publicRepeatedSourcePaidProduct_itemCount_le
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L)
    (product : ActualPaletteFixedWidthOperator P.palette
      source.val.variableCount)
    (hrun :
      (actualPaletteAnyWidthWordCappedFoldProgram P.palette
        signatureEncoding).run
          (((R.repeatedSourceCapProgram signatureEncoding).run source,
              (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
                signatureEncoding).run source.val.variableCount),
            (R.publicRepeatedFactorRowProgram P
              signatureEncoding).run source) =
        ((R.repeatedSourceCapProgram signatureEncoding).run source,
          product.asAnyWidth)) :
    product.val.itemCount ≤
      4 * source.val.variableCount +
        source.val.constraints.length *
          (R.repeatedGeneratorCoefficient *
            ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 4) := by
  obtain ⟨chosenEntries, hchosen, _⟩ :=
    R.exists_publicRepeatedChosenRow P signatureEncoding source
  let entries := chosenEntries.map ChosenActualFixedWidthOperator.actual
  have hentriesRun : entries.map
      ActualPaletteFixedWidthOperator.asAnyWidth =
        (R.publicRepeatedFactorRowProgram P signatureEncoding).run source := by
    simpa only [entries, List.map_map, Function.comp_def] using hchosen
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
    have h := congrArg List.length hentriesRun
    rw [R.publicRepeatedFactorRowProgram_run] at h
    simpa only [List.length_map,
      R.publicRepeatedFactorRow_length P signatureEncoding source] using h
  let initial := actualPaletteFixedWidthIdentity P.palette
    source.val.variableCount
  obtain ⟨bounded, hstate, hbound⟩ :=
    actualPaletteAnyWidthWordStep_stateAfter_itemCount_le
      P.palette signatureEncoding source.val.variableCount
      (R.repeatedGeneratorCoefficient *
        ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 4)
      initial entries hentries
  have hprefix : ∀ consumed remaining,
      entries.map ActualPaletteFixedWidthOperator.asAnyWidth =
        consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding P.palette
        signatureEncoding).size
          (stateAfter
            (actualPaletteAnyWidthWordStepProgram P.palette
              signatureEncoding).run initial.asAnyWidth consumed) ≤
        (R.repeatedSourceCapProgram signatureEncoding).run source := by
    intro consumed remaining hsplit
    have hidentity := actualPaletteFixedWidthIdentity_program
      P.palette signatureEncoding source.val.variableCount
    rw [← hidentity]
    exact R.repeatedSourceCap_covers P signatureEncoding source
      consumed remaining (hentriesRun.symm.trans hsplit)
  have hfold := actualPaletteAnyWidthWordCappedFoldProgram_run_of_prefixBound
    P.palette signatureEncoding
    ((R.repeatedSourceCapProgram signatureEncoding).run source)
    initial.asAnyWidth
    (entries.map ActualPaletteFixedWidthOperator.asAnyWidth)
    hprefix
  dsimp only [initial] at hfold
  rw [← actualPaletteFixedWidthIdentity_program] at hfold
  rw [hentriesRun, hrun] at hfold
  have hsame : product.asAnyWidth = bounded.asAnyWidth := by
    have hresult := congrArg Prod.snd hfold
    rw [foldWords_eq_stateAfter] at hresult
    rw [actualPaletteFixedWidthIdentity_program,
      ← hentriesRun] at hresult
    exact hresult.trans hstate
  have hcount := congrArg
    (fun code : ActualPaletteAnyWidthOperator P.palette =>
      code.val.2.itemCount) hsame
  change product.val.itemCount = bounded.val.itemCount at hcount
  have hinitial : initial.val.itemCount =
      4 * source.val.variableCount := by
    change (OrderedGadget.identity P.K d source.val.variableCount).itemCount =
      4 * source.val.variableCount
    exact OrderedGadget.identity_itemCount P.K d _
  rw [hinitial, hentriesLength] at hbound
  rw [hcount]
  exact hbound

/-- The final computed closed gadget's free-circle count is bounded
by the cap printed from the public CSP source. -/
theorem FixedActualCSPRoutingResources.publicRepeatedSourcePaidTrace_circles_le
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L)
    (product : ActualPaletteFixedWidthOperator P.palette
      source.val.variableCount)
    (hrun :
      (actualPaletteAnyWidthWordCappedFoldProgram P.palette
        signatureEncoding).run
          (((R.repeatedSourceCapProgram signatureEncoding).run source,
              (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
                signatureEncoding).run source.val.variableCount),
            (R.publicRepeatedFactorRowProgram P
              signatureEncoding).run source) =
        ((R.repeatedSourceCapProgram signatureEncoding).run source,
          product.asAnyWidth)) :
    ((actualPaletteTraceAllProgram P.palette
      signatureEncoding).run product.asAnyWidth).val.shape.circles ≤
      (R.repeatedSourceCapProgram signatureEncoding).run source := by
  have hcircle :
      ((actualPaletteTraceAllProgram P.palette
        signatureEncoding).run product.asAnyWidth).val.shape.circles ≤
      ((actualPaletteTraceAllProgram P.palette
        signatureEncoding).run product.asAnyWidth).val.itemCount := by
    rw [actualPaletteTraceAllProgram_run_val]
    rw [OrderedGadget.itemCount_eq]
    omega
  have htrace :
      ((actualPaletteTraceAllProgram P.palette
        signatureEncoding).run product.asAnyWidth).val.itemCount ≤
      product.val.itemCount := by
    rw [actualPaletteTraceAllProgram_run_val]
    change (OrderedGadget.traceAll source.val.variableCount
      product.val).itemCount ≤ product.val.itemCount
    have h := OrderedGadget.itemCount_traceAll_add_three_mul_le
      source.val.variableCount product.val
    omega
  have hproduct := R.publicRepeatedSourcePaidProduct_itemCount_le
    P signatureEncoding source product hrun
  have hstruct := actualPaletteWordPrefixCap_structuralBudget_le
    P.palette signatureEncoding source.val.variableCount
    (4 * source.val.variableCount)
    (R.repeatedGeneratorCoefficient *
      ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 4)
    source.val.constraints.length
  have hcap := R.repeatedPrefixCap_le_program
    signatureEncoding source
  exact hcircle.trans (htrace.trans
    (hproduct.trans (hstruct.trans hcap)))

/-- The unary cap is also a source-paid list of loop markers. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedCircleMarkersProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L) (List Unit)
      (publicRepeatedInstanceInputBitEncoding L)
      (listBitEncoding unitBitEncoding) :=
  unaryMarkers.comp (R.repeatedSourceCapProgram signatureEncoding)

/-- A repeated instance gets as many circle markers as its repeated source cap. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedCircleMarkersProgram_length
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    ((R.publicRepeatedCircleMarkersProgram P
      signatureEncoding).run source).length =
      (R.repeatedSourceCapProgram signatureEncoding).run source := by
  simp [FixedActualCSPRoutingResources.publicRepeatedCircleMarkersProgram,
    unaryMarkers]

end SymPlGH.Bridge
