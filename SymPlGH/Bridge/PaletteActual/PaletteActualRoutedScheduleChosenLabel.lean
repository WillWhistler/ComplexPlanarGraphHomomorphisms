module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedScheduleLabelProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairScheduleFold

/-!
# Chosen certificates through the whole physical shrinking schedule

Each typed identification step has an exact actual-code run and a
matching chosen label update. The map/reverse/flatten label printer
therefore describes the same chosen certificate as the actual
dependent-width fold at the final width.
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

/-- A genuine typed schedule ends in a chosen actual operator whose
full vertex-label stream is printed by the costed schedule program. -/
theorem FixedActualCSPRoutingResources.exists_chosenRoutedScheduleFold
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (initial : ChosenActualFixedWidthOperator palette source) :
    ∃ final : ChosenActualFixedWidthOperator palette target,
      foldWords
        (R.routedLastPairTableStepProgram signatureEncoding).run
        (initial.actual.asAnyWidth,
          schedule.stepRouteTables) =
        final.actual.asAnyWidth ∧
      R.routedScheduleLabelWordsProgram.run
        (initial.labelWords, schedule.stepRouteTables) =
        final.labelWords := by
  induction schedule with
  | done width =>
      refine ⟨initial, rfl, ?_⟩
      simp [R.routedScheduleLabelWordsProgram_run,
        DiagonalIdentificationSchedule.stepRouteTables]
  | relabel n permutation =>
      refine ⟨initial, rfl, ?_⟩
      simp [R.routedScheduleLabelWordsProgram_run,
        DiagonalIdentificationSchedule.stepRouteTables]
  | step permutation tail ih =>
      rename_i left target
      let table : FinitePermutationTable :=
        ⟨left + 1,
          (permutation : Fin (left + 2) → Fin (left + 2))⟩
      obtain ⟨next, hstep, hstepLabels⟩ :=
        R.exists_chosenRoutedTableStep signatureEncoding
          left permutation table rfl initial
      obtain ⟨final, htail, htailLabels⟩ := ih next
      refine ⟨final, ?_, ?_⟩
      · have hstep' :
            (R.routedLastPairTableStepProgram signatureEncoding).run
              (initial.actual.asAnyWidth,
                ⟨left + 1,
                  (permutation : Fin (left + 2) →
                    Fin (left + 2))⟩) =
              next.actual.asAnyWidth := by
            simpa only [table] using hstep
        simp only [DiagonalIdentificationSchedule.stepRouteTables,
          foldWords, List.foldl_cons, hstep']
        exact htail
      · have hfold :=
          R.routedStepLabelFold_eq_scheduleWords
            initial.labelWords
              (table :: tail.stepRouteTables)
        simp only [DiagonalIdentificationSchedule.stepRouteTables]
        rw [← hfold]
        change stateAfter R.routedStepLabelWordsProgram.run
          (R.routedStepLabelWordsProgram.run
            (initial.labelWords, table))
              tail.stepRouteTables = final.labelWords
        rw [hstepLabels,
          R.routedStepLabelFold_eq_scheduleWords]
        exact htailLabels

end SymPlGH.Bridge
