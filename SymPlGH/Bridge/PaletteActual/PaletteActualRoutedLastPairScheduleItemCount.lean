module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairUniformBudget

/-!
# Polynomial structural growth of a typed routed schedule

Each physical identification decreases width by one and adds at most
the source-width route budget. Hence every genuine run of a typed
schedule has item count linear in its number of steps, with a
polynomial coefficient in the original width and fixed gadget sizes.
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

/-- The exact physical fold stays diagonal and grows linearly in the
number of identification steps under a fixed source-width budget. -/
theorem FixedActualCSPRoutingResources.routedLastPairScheduleFold_itemCount_le
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (sourceWidth : ℕ)
    (hsource : source ≤ sourceWidth) :
    ∃ final : ActualPaletteFixedWidthOperator palette target,
      foldWords
        (R.routedLastPairTableStepProgram signatureEncoding).run
        (initial.asAnyWidth, schedule.stepRouteTables) =
          final.asAnyWidth ∧
      final.val.operatorMatrix =
        Matrix.diagonal (schedule.physicalStepTable R table) ∧
      final.val.itemCount ≤ initial.val.itemCount +
        schedule.identificationCount *
          R.routedUniformItemBudget sourceWidth := by
  induction schedule with
  | done width =>
      exact ⟨initial, rfl, hdiagonal, by simp⟩
  | relabel n permutation =>
      exact ⟨initial, rfl, hdiagonal, by simp⟩
  | step permutation tail ih =>
      rename_i left target
      obtain ⟨next, hstep, hnextDiagonal, hnextCount⟩ :=
        R.routedLastPairTableStepProgram_diagonal_itemCount_le
          signatureEncoding left permutation table initial hdiagonal
      have hnextWidth : left + 1 ≤ sourceWidth := by
        omega
      obtain ⟨final, htail, hfinalDiagonal, hfinalCount⟩ :=
        ih (R.routedIdentifyStepTable left permutation table)
          next hnextDiagonal hnextWidth
      refine ⟨final, ?_, hfinalDiagonal, ?_⟩
      · simpa only [DiagonalIdentificationSchedule.stepRouteTables,
          foldWords, List.foldl_cons, hstep] using htail
      · have hbudget :=
          R.routedStepItemBudget_le_uniform left sourceWidth hsource
        simp only [DiagonalIdentificationSchedule.identificationCount,
          add_mul, one_mul] at *
        omega

end SymPlGH.Bridge
