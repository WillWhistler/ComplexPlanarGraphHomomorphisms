module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedStepChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalMatrix

/-!
# Chosen certificate and printed labels for the terminal sandwich

At positive width the terminal same-width route uses the chosen direct
and reciprocal crossings around the current chosen actual operator.
The printed row matches that exact physical code's standard palette
certificate.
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

/-- The table-only physical terminal client has a chosen actual
same-width output and exactly the printed terminal label row. -/
theorem FixedActualCSPRoutingResources.exists_chosenRoutedTerminal
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (table : FinitePermutationTable)
    (htable : table =
      ⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩)
    (current : ChosenActualFixedWidthOperator palette (n + 1)) :
    ∃ final : ChosenActualFixedWidthOperator palette (n + 1),
      (R.routedTerminalTableProgram signatureEncoding).run
        (current.actual.asAnyWidth, table) =
          final.actual.asAnyWidth ∧
      R.routedTerminalLabelWordsProgram.run
        (current.labelWords, table) = final.labelWords := by
  obtain ⟨direct, hdirectRun, hdirectLabels⟩ :=
    R.exists_directRouteWithPrintedLabels
      signatureEncoding n permutation
  obtain ⟨inverse, hinverseRun, hinverseLabels⟩ :=
    R.exists_inverseRouteWithPrintedLabels
      signatureEncoding n permutation
  have hdirect :
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).run
          (((table, n + 1), R.crossing.asAnyWidth),
            R.crossing.val.itemCount)).2 =
        direct.actual.asAnyWidth := by
    have h := congrArg Prod.snd hdirectRun
    simpa only [htable] using h
  obtain ⟨final, hfinalRun, hfinalLabels⟩ :=
    exists_chosenPermutationSandwich signatureEncoding
      (((table, n + 1), R.crossing.asAnyWidth),
        R.crossing.val.itemCount)
      direct current inverse hdirect
  have hinverse :
      ((actualPermutationTableInverseWriter palette
        signatureEncoding R.inverseCrossing
          R.inverseCrossing.val.itemCount).run
            (table, n + 1)).2 =
        inverse.actual.asAnyWidth := by
    have h := congrArg Prod.snd hinverseRun
    simpa only [htable] using h
  have hsandwich :
      (R.routedLastPairSandwichProgram signatureEncoding).run
        (current.actual.asAnyWidth, (table, n + 1)) =
          final.actual.asAnyWidth := by
    rw [R.routedLastPairSandwichProgram_run, hinverse]
    exact hfinalRun
  refine ⟨final, ?_, ?_⟩
  · rw [R.routedTerminalTableProgram_run]
    have hwidth : current.actual.asAnyWidth.val.1 = n + 1 := rfl
    rw [hwidth]
    exact hsandwich
  · rw [R.routedTerminalLabelWordsProgram_run,
      htable, hdirectLabels, hinverseLabels,
      hfinalLabels]

end SymPlGH.Bridge
