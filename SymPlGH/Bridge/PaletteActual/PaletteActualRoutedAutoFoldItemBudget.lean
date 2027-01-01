module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalItemBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedAutoCappedFold
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairScheduleItemCount
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairPrefixBound

/-!
# Structural budget of the automatically capped shrinking fold

The exact auto-capped physical fold is identified with the uncapped
typed schedule, whose item count is bounded. The equality is
of actual code; the bound does not follow merely from a diagonal
matrix equation.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- The auto-capped actual fold is the same printed code as the
typed schedule fold and obeys its polynomial structural bound. -/
theorem FixedActualCSPRoutingResources.routedAutoCappedScheduleFold_itemCount_le
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table) :
    let cap := actualPaletteWordPrefixCap palette
      signatureEncoding source initial.val.itemCount
        (R.routedUniformItemBudget source)
        schedule.identificationCount
    ∃ final : ActualPaletteFixedWidthOperator palette target,
      (R.routedAutoCappedFoldProgram signatureEncoding).run
        ((initial.val.itemCount, initial.asAnyWidth),
          schedule.stepRouteTables) =
        (cap, final.asAnyWidth) ∧
      final.val.operatorMatrix =
        Matrix.diagonal (schedule.physicalStepTable R table) ∧
      final.val.itemCount ≤ initial.val.itemCount +
        schedule.identificationCount *
          R.routedUniformItemBudget source := by
  dsimp only
  obtain ⟨final, hfold, hmatrix, hcount⟩ :=
    R.routedLastPairScheduleFold_itemCount_le
      signatureEncoding schedule table initial hdiagonal
      source le_rfl
  refine ⟨final, ?_, hmatrix, hcount⟩
  rw [R.routedAutoCappedFoldProgram_run,
    show initial.asAnyWidth.val.1 = source from rfl,
    schedule.stepRouteTables_length]
  have hprefix : ∀ consumed remaining,
      schedule.stepRouteTables = consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
          (stateAfter
            (R.routedLastPairTableStepProgram
              signatureEncoding).run initial.asAnyWidth
              consumed) ≤
        actualPaletteWordPrefixCap palette signatureEncoding
          source initial.val.itemCount
          (R.routedUniformItemBudget source)
          schedule.identificationCount := by
    intro consumed remaining hsplit
    exact R.routedWordPrefixCap_covers_schedule
      signatureEncoding schedule table initial hdiagonal
        initial.val.itemCount le_rfl consumed remaining hsplit
  rw [R.routedLastPairCappedFoldProgram_run_of_prefixBound
    signatureEncoding _ initial.asAnyWidth
      schedule.stepRouteTables hprefix]
  rw [hfold]

end SymPlGH.Bridge
