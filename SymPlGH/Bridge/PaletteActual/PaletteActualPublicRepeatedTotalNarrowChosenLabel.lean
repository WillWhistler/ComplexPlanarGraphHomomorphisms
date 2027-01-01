module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositivePlacedChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroPlacedChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalTerminalTable
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Total source-paid narrow labels for repeated CSP factors

The public zero-width decision selects the fold labels or the
positive terminal-route labels from the same source constraint.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The program printing the narrow labels of every repeated factor. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedTotalNarrowLabelWordsProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedScopeInput L) (List (List Bool))
      (publicRepeatedScopeInputBitEncoding L)
      (listBitEncoding bitstringEncoding) := by
  let W := listBitEncoding bitstringEncoding
  let seed := R.seed.seedLabelWordsProgram.comp
    (RawConstraint.labelProgram.comp
      (publicRepeatedRawConstraintProgram L))
  let tables := (publicConstraintPermutationTablesProgram P.K d).comp
    (publicRepeatedRawConstraintProgram L)
  let folded := R.routedScheduleLabelWordsProgram.comp
    (seed.fanout tables)
  let terminal := R.routedTerminalLabelWordsProgram.comp
    (folded.fanout (publicRepeatedTerminalOrDummyTableProgram L))
  exact (selectByBool W).comp
    ((publicRepeatedZeroWidthProgram L).fanout
      (folded.fanout terminal))

/-- The narrow label words program dispatches on whether the width is zero. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalNarrowLabelWordsProgram_run_stage
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedScopeInput L) :
    (R.publicRepeatedTotalNarrowLabelWordsProgram P).run input =
      if (publicRepeatedZeroWidthProgram L).run input then
        R.routedScheduleLabelWordsProgram.run
          ((R.seed.seedLabelWordsProgram).run
              input.val.val.1.label,
            (publicConstraintPermutationTablesProgram P.K d).run
              input.val.val.1)
      else R.routedTerminalLabelWordsProgram.run
        (R.routedScheduleLabelWordsProgram.run
          ((R.seed.seedLabelWordsProgram).run
              input.val.val.1.label,
            (publicConstraintPermutationTablesProgram P.K d).run
              input.val.val.1),
          (publicRepeatedTerminalOrDummyTableProgram L).run input) := by
  rfl

/-- On an input whose first scope is empty, the total narrow label program agrees with the
    zero-width program. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalNarrowLabelWordsProgram_run_zero
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedScopeInput L)
    (hzero : input.val.val.1.firstScope.length = 0) :
    (R.publicRepeatedTotalNarrowLabelWordsProgram P).run input =
      (R.publicRepeatedZeroNarrowLabelWordsProgram P).run
        ⟨input, hzero⟩ := by
  rw [R.publicRepeatedTotalNarrowLabelWordsProgram_run_stage,
    publicRepeatedZeroWidthProgram_run, hzero]
  rfl

/-- On an input whose first scope is nonempty, the total narrow label program agrees with the
    positive-width program. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalNarrowLabelWordsProgram_run_positive
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedScopeInput L)
    (hpositive : 0 < input.val.val.1.firstScope.length) :
    (R.publicRepeatedTotalNarrowLabelWordsProgram P).run input =
      (R.publicRepeatedPositiveNarrowLabelWordsProgram P).run
        ⟨input, hpositive⟩ := by
  have hzero : input.val.val.1.firstScope.length ≠ 0 :=
    Nat.ne_of_gt hpositive
  rw [R.publicRepeatedTotalNarrowLabelWordsProgram_run_stage,
    publicRepeatedZeroWidthProgram_run,
    show decide (input.val.val.1.firstScope.length = 0) = false
      from decide_eq_false hzero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [publicRepeatedTerminalOrDummyTableProgram_run_positive
    L input hpositive]
  rw [R.publicRepeatedPositiveNarrowLabelWordsProgram_run,
    R.routedFullLabelWordsProgram_run]

end SymPlGH.Bridge
