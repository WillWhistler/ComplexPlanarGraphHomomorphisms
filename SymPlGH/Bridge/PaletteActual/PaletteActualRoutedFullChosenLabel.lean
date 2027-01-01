module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedAutoCappedChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedAutoTerminalOfficial

/-!
# Costed labels for the complete positive-width physical route

The shrinking schedule and final same-width permutation have separate
chosen-certificate theorems. Their source-paid label programs compose
in the same order as the actual code programs. The resulting chosen
operator is the complete automatically capped physical route output.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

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

/-- Standard-TM2 row printer for the whole shrinking schedule followed
by its terminal same-width physical permutation. -/
noncomputable def FixedActualCSPRoutingResources.routedFullLabelWordsProgram
    (R : FixedActualCSPRoutingResources palette L) :
    Program
      ((List (List Bool) × List FinitePermutationTable) ×
        FinitePermutationTable)
      (List (List Bool))
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding bitstringEncoding)
          (listBitEncoding finitePermutationTableBitEncoding))
        finitePermutationTableBitEncoding)
      (listBitEncoding bitstringEncoding) := by
  let W := listBitEncoding bitstringEncoding
  let T := finitePermutationTableBitEncoding
  let FoldInput := prodBitEncoding W (listBitEncoding T)
  let Input := prodBitEncoding FoldInput T
  let foldInput : Program _ _ Input FoldInput :=
    projectFirst FoldInput T
  let terminal : Program _ _ Input T :=
    projectSecond FoldInput T
  let folded := R.routedScheduleLabelWordsProgram.comp foldInput
  exact R.routedTerminalLabelWordsProgram.comp
    (folded.fanout terminal)

/-- The routed full label program writes the full label words. -/
@[simp] theorem FixedActualCSPRoutingResources.routedFullLabelWordsProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (initial : List (List Bool))
    (tables : List FinitePermutationTable)
    (terminal : FinitePermutationTable) :
    R.routedFullLabelWordsProgram.run
        ((initial, tables), terminal) =
      R.routedTerminalLabelWordsProgram.run
        (R.routedScheduleLabelWordsProgram.run
          (initial, tables), terminal) := rfl

/-- A complete positive-width route has one chosen output whose
actual code and palette labels are both computed by standard-TM2
programs from the stated source words. -/
theorem FixedActualCSPRoutingResources.exists_chosenFullAutoRoute
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source : ℕ} (n : ℕ)
    (schedule : DiagonalIdentificationSchedule source (n + 1))
    (table : (Fin source → Domain d) → F)
    (initial : ChosenActualFixedWidthOperator palette source)
    (hdiagonal : initial.actual.val.operatorMatrix =
      Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.actual.val.itemCount ≤ initialBudget) :
    let terminal : FinitePermutationTable :=
      ⟨n, (schedule.terminalPermutation :
        Fin (n + 1) → Fin (n + 1))⟩
    ∃ final : ChosenActualFixedWidthOperator palette (n + 1),
      (R.routedAutoCappedTerminalProgram signatureEncoding).run
        (((initialBudget, initial.actual.asAnyWidth),
          schedule.stepRouteTables), terminal) =
          final.actual.asAnyWidth ∧
      R.routedFullLabelWordsProgram.run
        ((initial.labelWords, schedule.stepRouteTables), terminal) =
          final.labelWords := by
  dsimp only
  let terminal : FinitePermutationTable :=
    ⟨n, (schedule.terminalPermutation :
      Fin (n + 1) → Fin (n + 1))⟩
  obtain ⟨folded, hfold, hfoldLabels⟩ :=
    R.exists_chosenAutoCappedScheduleFold signatureEncoding
      schedule table initial hdiagonal initialBudget hinitial
  obtain ⟨final, hterminal, hterminalLabels⟩ :=
    R.exists_chosenRoutedTerminal signatureEncoding n
      schedule.terminalPermutation terminal rfl folded
  refine ⟨final, ?_, ?_⟩
  · rw [R.routedAutoCappedTerminalProgram_run_stage,
      hfold]
    exact hterminal
  · rw [R.routedFullLabelWordsProgram_run,
      hfoldLabels]
    exact hterminalLabels

end SymPlGH.Bridge
