module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedAutoFoldItemBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedAutoTerminalOfficial
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalMatrix

/-!
# Structural budget of the positive-width routed terminal

The automatically capped shrinking fold emits the exact typed
schedule code. The positive-width terminal table then adds the two
checked permutation-route budgets. This theorem carries code and
item-count information through the very same costed program.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- The complete positive-width route is bounded by the source seed,
its shrinking steps, and two terminal permutation words. -/
theorem FixedActualCSPRoutingResources.routedAutoCappedTerminal_itemCount_le
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source : ℕ} (n : ℕ)
    (schedule : DiagonalIdentificationSchedule source (n + 1))
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table) :
    ∃ final : ActualPaletteFixedWidthOperator palette (n + 1),
      (R.routedAutoCappedTerminalProgram signatureEncoding).run
        (((initial.val.itemCount, initial.asAnyWidth),
            schedule.stepRouteTables),
          ⟨n, (schedule.terminalPermutation :
            Fin (n + 1) → Fin (n + 1))⟩) =
        final.asAnyWidth ∧
      final.val.itemCount ≤
        initial.val.itemCount +
          schedule.identificationCount *
            R.routedUniformItemBudget source +
          actualTableRouteItemBound (n + 1)
            R.crossing.val.itemCount +
          actualTableRouteItemBound (n + 1)
            R.inverseCrossing.val.itemCount := by
  obtain ⟨folded, hfold, hmatrix, hfoldCount⟩ :=
    R.routedAutoCappedScheduleFold_itemCount_le
      signatureEncoding schedule table initial hdiagonal
  obtain ⟨final, hterminal, _⟩ :=
    R.routedTerminalTableProgram_matrix signatureEncoding
      n schedule.terminalPermutation
      (schedule.physicalStepTable R table) folded hmatrix
  have hterminalCount :=
    R.routedTerminalTableProgram_itemCount_le
      signatureEncoding n schedule.terminalPermutation folded
  rw [hterminal] at hterminalCount
  have hfinalCount : final.val.itemCount ≤
      actualTableRouteItemBound (n + 1)
          R.crossing.val.itemCount + folded.val.itemCount +
        actualTableRouteItemBound (n + 1)
          R.inverseCrossing.val.itemCount := by
    simpa only [ActualPaletteFixedWidthOperator.asAnyWidth]
      using hterminalCount
  refine ⟨final, ?_, ?_⟩
  · rw [R.routedAutoCappedTerminalProgram_run_stage,
      hfold]
    exact hterminal
  · omega

end SymPlGH.Bridge
