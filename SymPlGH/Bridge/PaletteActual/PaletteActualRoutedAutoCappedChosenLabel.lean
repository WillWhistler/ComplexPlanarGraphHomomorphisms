module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedScheduleChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedAutoCappedFold

/-!
# Chosen labels through the automatically capped physical fold

The source-width polynomial cap covers every genuine schedule prefix.
Thus the automatically capped physical program returns the same
chosen actual output as the uncapped dependent-width induction, with
exactly the source-paid label row printed by the schedule program.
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
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- The automatic cap preserves both the chosen actual code and its
matching chosen palette-label stream for a typed route schedule. -/
theorem FixedActualCSPRoutingResources.exists_chosenAutoCappedScheduleFold
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (initial : ChosenActualFixedWidthOperator palette source)
    (hdiagonal : initial.actual.val.operatorMatrix =
      Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.actual.val.itemCount ≤ initialBudget) :
    let cap := actualPaletteWordPrefixCap palette
      signatureEncoding source initialBudget
        (R.routedUniformItemBudget source)
        schedule.identificationCount
    ∃ final : ChosenActualFixedWidthOperator palette target,
      (R.routedAutoCappedFoldProgram signatureEncoding).run
        ((initialBudget, initial.actual.asAnyWidth),
          schedule.stepRouteTables) =
          (cap, final.actual.asAnyWidth) ∧
      R.routedScheduleLabelWordsProgram.run
        (initial.labelWords, schedule.stepRouteTables) =
          final.labelWords := by
  dsimp only
  obtain ⟨final, hfold, hlabels⟩ :=
    R.exists_chosenRoutedScheduleFold signatureEncoding
      schedule initial
  refine ⟨final, ?_, hlabels⟩
  have hprefix : ∀ consumed remaining,
      schedule.stepRouteTables = consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
          (stateAfter
            (R.routedLastPairTableStepProgram signatureEncoding).run
            initial.actual.asAnyWidth consumed) ≤
        actualPaletteWordPrefixCap palette signatureEncoding
          source initialBudget (R.routedUniformItemBudget source)
            schedule.identificationCount := by
    intro consumed remaining hsplit
    exact R.routedWordPrefixCap_covers_schedule
      signatureEncoding schedule table initial.actual
        hdiagonal initialBudget hinitial consumed remaining hsplit
  rw [R.routedAutoCappedFoldProgram_run,
    schedule.stepRouteTables_length]
  have hwidth : initial.actual.asAnyWidth.val.1 = source := rfl
  rw [hwidth]
  rw [R.routedLastPairCappedFoldProgram_run_of_prefixBound
    signatureEncoding _ initial.actual.asAnyWidth
      schedule.stepRouteTables hprefix]
  rw [hfold]

end SymPlGH.Bridge
