module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedPrefixCapProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairPrefixBound
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Automatically capped physical routed fold

The complete initial actual code supplies its width, while a unary
initial-item budget and the framed permutation-table list supply the
other two source quantities. A standard TM2 computes the polynomial
cap and feeds it to the costed physical fold.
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

/-- Compute and use the full source-paid polynomial cap without a
separate cap supplied by the caller. -/
noncomputable def FixedActualCSPRoutingResources.routedAutoCappedFoldProgram
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      ((ℕ × ActualPaletteAnyWidthOperator palette) ×
        List FinitePermutationTable)
      (ℕ × ActualPaletteAnyWidthOperator palette)
      (inputEncoding
        (prodBitEncoding unaryNatBitEncoding
          (actualPaletteAnyWidthOperatorBitEncoding palette
            signatureEncoding))
        finitePermutationTableBitEncoding)
      (cappedThreadStateEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let U := unaryNatBitEncoding
  let T := finitePermutationTableBitEncoding
  let UA := prodBitEncoding U A
  let Input := inputEncoding UA T
  let state : Program _ _ Input UA :=
    projectFirst UA (listBitEncoding T)
  let tables : Program _ _ Input (listBitEncoding T) :=
    projectSecond UA (listBitEncoding T)
  let budget := (projectFirst U A).comp state
  let current := (projectSecond U A).comp state
  let width :=
    ((anyWidthOperatorWidthProgram signatureEncoding).comp
      (Program.eraseSubtype
        (anyWidthOperatorBitEncoding signatureEncoding) _)).comp
          current
  let steps := (framedListLengthUnary T).comp tables
  let cap := (R.routedPrefixCapProgram signatureEncoding).comp
    ((width.fanout budget).fanout steps)
  let foldInput := (cap.fanout current).fanout tables
  exact (R.routedLastPairCappedFoldProgram
    signatureEncoding).comp foldInput

/-- Exact source-level run equation for the automatically computed
cap. -/
theorem FixedActualCSPRoutingResources.routedAutoCappedFoldProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (initialBudget : ℕ)
    (initial : ActualPaletteAnyWidthOperator palette)
    (tables : List FinitePermutationTable) :
    (R.routedAutoCappedFoldProgram signatureEncoding).run
        ((initialBudget, initial), tables) =
      (R.routedLastPairCappedFoldProgram signatureEncoding).run
        ((actualPaletteWordPrefixCap palette signatureEncoding
            initial.val.1 initialBudget
            (R.routedUniformItemBudget initial.val.1)
            tables.length,
          initial), tables) := by
  change (R.routedLastPairCappedFoldProgram signatureEncoding).run
    (((R.routedPrefixCapProgram signatureEncoding).run
      ((initial.val.1, initialBudget), tables.length),
      initial), tables) = _
  rw [R.routedPrefixCapProgram_run]

/-- For a genuine typed schedule and a sufficient initial physical
item budget, the automatic cap never fires. -/
theorem FixedActualCSPRoutingResources.routedAutoCappedScheduleFold_exact
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.val.itemCount ≤ initialBudget) :
    let cap := actualPaletteWordPrefixCap palette
      signatureEncoding source initialBudget
        (R.routedUniformItemBudget source)
        schedule.identificationCount
    ∃ final : ActualPaletteFixedWidthOperator palette target,
      (R.routedAutoCappedFoldProgram signatureEncoding).run
        ((initialBudget, initial.asAnyWidth),
          schedule.stepRouteTables) =
          (cap, final.asAnyWidth) ∧
      final.val.operatorMatrix =
        Matrix.diagonal (schedule.physicalStepTable R table) := by
  dsimp only
  rw [R.routedAutoCappedFoldProgram_run]
  rw [schedule.stepRouteTables_length]
  exact R.routedLastPairCappedScheduleFold_exact_of_budgets
    signatureEncoding schedule table initial hdiagonal
      initialBudget hinitial

end SymPlGH.Bridge
