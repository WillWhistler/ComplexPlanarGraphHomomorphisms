module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedStepLabelProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedSandwichLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualChosenIdentifyLast
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairTableMatrix

/-!
# Chosen certificate and printed labels for one physical routed shrink

The chosen direct and reciprocal routes sandwich the chosen current
operator. The physical last-pair writer then adds the crossing and
inverse curl. This theorem ties the resulting actual code and its
source-paid label row to the same chosen standard palette certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- The actual routed step has a chosen output whose label row is
exactly the costed row printer's output. The table-only client is a
separate wrapper around this explicit-width step. -/
theorem FixedActualCSPRoutingResources.exists_chosenRoutedStep
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (permutation : Equiv.Perm (Fin (left + 2)))
    (table : FinitePermutationTable)
    (htable : table =
      ⟨left + 1,
        (permutation : Fin (left + 2) → Fin (left + 2))⟩)
    (current : ChosenActualFixedWidthOperator palette (left + 2)) :
    ∃ final : ChosenActualFixedWidthOperator palette (left + 1),
      (R.routedLastPairStepProgram signatureEncoding).run
        (current.actual.asAnyWidth, (table, left + 2)) =
          final.actual.asAnyWidth ∧
      R.routedStepLabelWordsProgram.run
        (current.labelWords, table) = final.labelWords := by
  obtain ⟨direct, hdirectRun, hdirectLabels⟩ :=
    R.exists_directRouteWithPrintedLabels
      signatureEncoding (left + 1) permutation
  obtain ⟨inverse, hinverseRun, hinverseLabels⟩ :=
    R.exists_inverseRouteWithPrintedLabels
      signatureEncoding (left + 1) permutation
  have hdirect :
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).run
          (((table, left + 2), R.crossing.asAnyWidth),
            R.crossing.val.itemCount)).2 =
        direct.actual.asAnyWidth := by
    have h := congrArg Prod.snd hdirectRun
    simpa only [htable] using h
  obtain ⟨sandwich, hsandwichRun, hsandwichLabels⟩ :=
    exists_chosenPermutationSandwich signatureEncoding
      (((table, left + 2), R.crossing.asAnyWidth),
        R.crossing.val.itemCount)
      direct current inverse hdirect
  have hinverse :
      ((actualPermutationTableInverseWriter palette
        signatureEncoding R.inverseCrossing
          R.inverseCrossing.val.itemCount).run
            (table, left + 2)).2 =
        inverse.actual.asAnyWidth := by
    have h := congrArg Prod.snd hinverseRun
    simpa only [htable] using h
  have hsandwich :
      (R.routedLastPairSandwichProgram signatureEncoding).run
        (current.actual.asAnyWidth, (table, left + 2)) =
          sandwich.actual.asAnyWidth := by
    rw [R.routedLastPairSandwichProgram_run, hinverse]
    exact hsandwichRun
  obtain ⟨final, curl, hcurlRun, hidentifyRun,
      hidentifyLabels⟩ :=
    R.exists_chosenIdentifyLast signatureEncoding left sandwich
  let input : ActualPaletteLastPairInput palette :=
    ⟨(left, sandwich.actual.asAnyWidth), rfl⟩
  obtain ⟨curl', hcurl', hwriter⟩ :=
    actualPaletteLastPairWriter_run palette signatureEncoding
      R.crossing R.inverseCurl input
  have hcurlEq : curl' = curl := by
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj_iff.mp
      (congrArg Subtype.val
        (hcurl'.symm.trans hcurlRun))).2
  subst curl'
  have hlast :
      (actualPaletteLastPairStepProgram palette
        signatureEncoding R.crossing R.inverseCurl).run
          (sandwich.actual.asAnyWidth, ()) =
        final.actual.asAnyWidth := by
    have hvalid := actualPaletteLastPairStepProgram_run_valid
      palette signatureEncoding R.crossing R.inverseCurl input
    exact hvalid.trans (hwriter.trans hidentifyRun)
  have hstep :
      (R.routedLastPairStepProgram signatureEncoding).run
        (current.actual.asAnyWidth, (table, left + 2)) =
          final.actual.asAnyWidth :=
    R.routedLastPairStepProgram_run_of_sandwich
      signatureEncoding current.actual.asAnyWidth table
        (left + 2) sandwich.actual.asAnyWidth
        final.actual.asAnyWidth hsandwich hlast
  refine ⟨final, ?_, ?_⟩
  · exact hstep
  · rw [R.routedStepLabelWordsProgram_run,
      htable, hdirectLabels, hinverseLabels]
    rw [hidentifyLabels, hsandwichLabels]

/-- The public table-only client obtains its width from the current
actual code and retains the same chosen label certificate. -/
theorem FixedActualCSPRoutingResources.exists_chosenRoutedTableStep
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (permutation : Equiv.Perm (Fin (left + 2)))
    (table : FinitePermutationTable)
    (htable : table =
      ⟨left + 1,
        (permutation : Fin (left + 2) → Fin (left + 2))⟩)
    (current : ChosenActualFixedWidthOperator palette (left + 2)) :
    ∃ final : ChosenActualFixedWidthOperator palette (left + 1),
      (R.routedLastPairTableStepProgram signatureEncoding).run
        (current.actual.asAnyWidth, table) =
          final.actual.asAnyWidth ∧
      R.routedStepLabelWordsProgram.run
        (current.labelWords, table) = final.labelWords := by
  obtain ⟨final, hstep, hlabels⟩ :=
    R.exists_chosenRoutedStep signatureEncoding left
      permutation table htable current
  refine ⟨final, ?_, hlabels⟩
  rw [R.routedLastPairTableStepProgram_run]
  have hwidth : current.actual.asAnyWidth.val.1 = left + 2 := rfl
  rw [hwidth]
  exact hstep

end SymPlGH.Bridge
