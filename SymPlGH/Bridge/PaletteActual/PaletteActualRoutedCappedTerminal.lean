module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairPrefixBound
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalSchedule
public import SymPlGH.Bridge.PaletteActual.PaletteActualTraceAllProgram

/-!
# Costed terminal completion of a capped physical routed schedule

The completed route consumes the complete actual operator, unary cap,
each finite permutation table, and the terminal table. The scalar
factor is recorded explicitly; the final actual gadget is not replaced
by an abstract table in the program interface.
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

/-- On positive final width, apply one actual same-width terminal
permutation to the output of the capped shrinking fold. -/
noncomputable def FixedActualCSPRoutingResources.routedCappedTerminalProgram
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (((ℕ × ActualPaletteAnyWidthOperator palette) ×
        List FinitePermutationTable) × FinitePermutationTable)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (inputEncoding
          (cappedThreadStateEncoding
            (actualPaletteAnyWidthOperatorBitEncoding palette
              signatureEncoding))
          finitePermutationTableBitEncoding)
        finitePermutationTableBitEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let T := finitePermutationTableBitEncoding
  let FoldInput := inputEncoding (cappedThreadStateEncoding A) T
  let Source := prodBitEncoding FoldInput T
  let foldInput : Program _ _ Source FoldInput :=
    projectFirst FoldInput T
  let terminal : Program _ _ Source T :=
    projectSecond FoldInput T
  let folded := (R.routedLastPairCappedFoldProgram
    signatureEncoding).comp foldInput
  let current := (projectSecond unaryNatBitEncoding A).comp folded
  exact (R.routedTerminalTableProgram signatureEncoding).comp
    (current.fanout terminal)

/-- The routed capped terminal program writes the capped terminal boundary. -/
@[simp] theorem FixedActualCSPRoutingResources.routedCappedTerminalProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (foldInput : (ℕ × ActualPaletteAnyWidthOperator palette) ×
      List FinitePermutationTable)
    (terminal : FinitePermutationTable) :
    (R.routedCappedTerminalProgram signatureEncoding).run
        (foldInput, terminal) =
      (R.routedTerminalTableProgram signatureEncoding).run
        (((R.routedLastPairCappedFoldProgram
          signatureEncoding).run foldInput).2, terminal) := by
  rfl

/-- The source-paid positive-width route has the complete abstract
diagonal, up to the stated invertible physical scalar. -/
theorem FixedActualCSPRoutingResources.routedCappedTerminal_diagonal
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source : ℕ} (n : ℕ)
    (schedule : DiagonalIdentificationSchedule source (n + 1))
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.val.itemCount ≤ initialBudget) :
    let cap := actualPaletteWordPrefixCap palette
      signatureEncoding source initialBudget
        (R.routedUniformItemBudget source)
        schedule.identificationCount
    let terminal : FinitePermutationTable :=
      ⟨n, (schedule.terminalPermutation :
        Fin (n + 1) → Fin (n + 1))⟩
    let scalar : Fˣ := R.inverseCrossingScalar ^
      (adjacentWordOfTable n schedule.terminalPermutation).length
    ∃ final : ActualPaletteFixedWidthOperator palette (n + 1),
      (R.routedCappedTerminalProgram signatureEncoding).run
        ((((cap, initial.asAnyWidth),
          schedule.stepRouteTables), terminal)) =
        final.asAnyWidth ∧
      final.val.operatorMatrix = Matrix.diagonal
        (fun assignment =>
          (scalar : F) * schedule.physicalStepScalar R *
            schedule.applyTable table assignment) := by
  dsimp only
  obtain ⟨final, hterminal, hmatrix⟩ :=
    R.routedScheduleTerminal_diagonal signatureEncoding
      n schedule table initial hdiagonal
  refine ⟨final, ?_, hmatrix⟩
  have hprefix : ∀ consumed remaining,
      schedule.stepRouteTables = consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
          (stateAfter
            (R.routedLastPairTableStepProgram
              signatureEncoding).run initial.asAnyWidth
                consumed) ≤
        actualPaletteWordPrefixCap palette signatureEncoding
          source initialBudget (R.routedUniformItemBudget source)
            schedule.identificationCount := by
    intro consumed remaining hsplit
    exact R.routedWordPrefixCap_covers_schedule
      signatureEncoding schedule table initial hdiagonal
        initialBudget hinitial consumed remaining hsplit
  rw [R.routedCappedTerminalProgram_run]
  rw [R.routedLastPairCappedFoldProgram_run_of_prefixBound
    signatureEncoding _ initial.asAnyWidth
      schedule.stepRouteTables hprefix]
  exact hterminal

/-- The closed actual gadget has the identified table sum multiplied
by the explicit physical route scalar. Width zero is handled by the
separate shrinking-fold theorem and has no terminal sandwich. -/
theorem FixedActualCSPRoutingResources.routedCappedTerminal_closed_value
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source : ℕ} (n : ℕ)
    (schedule : DiagonalIdentificationSchedule source (n + 1))
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.val.itemCount ≤ initialBudget) :
    let cap := actualPaletteWordPrefixCap palette
      signatureEncoding source initialBudget
        (R.routedUniformItemBudget source)
        schedule.identificationCount
    let terminal : FinitePermutationTable :=
      ⟨n, (schedule.terminalPermutation :
        Fin (n + 1) → Fin (n + 1))⟩
    let scalar : Fˣ := R.inverseCrossingScalar ^
      (adjacentWordOfTable n schedule.terminalPermutation).length
    ((actualPaletteTraceAllProgram palette
      signatureEncoding).run
        ((R.routedCappedTerminalProgram signatureEncoding).run
          ((((cap, initial.asAnyWidth),
            schedule.stepRouteTables), terminal)))).val.evaluate
              Fin.elim0 =
      (scalar : F) * schedule.physicalStepScalar R *
        ∑ assignment : Fin (n + 1) → Domain d,
          schedule.applyTable table assignment := by
  dsimp only
  obtain ⟨final, hrun, hmatrix⟩ :=
    R.routedCappedTerminal_diagonal signatureEncoding
      n schedule table initial hdiagonal
        initialBudget hinitial
  rw [hrun]
  have hmatrix' :
      final.val.operatorMatrix =
        (((R.inverseCrossingScalar ^
          (adjacentWordOfTable n
            schedule.terminalPermutation).length : Fˣ) : F) *
          schedule.physicalStepScalar R) •
            Matrix.diagonal (schedule.applyTable table) := by
    rw [hmatrix]
    classical
    ext row column
    by_cases h : row = column
    · subst column
      simp only [Matrix.diagonal_apply, ite_true,
        Matrix.smul_apply, smul_eq_mul]
    · simp only [Matrix.diagonal_apply, ite_eq_right h,
        Matrix.smul_apply, smul_zero]
  have htrace := actualPaletteTraceAllProgram_diagonal_value
    palette signatureEncoding final.asAnyWidth
      (schedule.applyTable table)
      (((R.inverseCrossingScalar ^
        (adjacentWordOfTable n
          schedule.terminalPermutation).length : Fˣ) : F) *
        schedule.physicalStepScalar R)
      hmatrix'
  exact htrace

/-- At final width zero the typed terminal bijection is vacuous. The
physical shrinking fold alone closes to the abstract identified sum,
times its explicit route-and-curl scalar. -/
theorem FixedActualCSPRoutingResources.routedCappedZero_closed_value
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source : ℕ}
    (schedule : DiagonalIdentificationSchedule source 0)
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.val.itemCount ≤ initialBudget) :
    let cap := actualPaletteWordPrefixCap palette
      signatureEncoding source initialBudget
        (R.routedUniformItemBudget source)
        schedule.identificationCount
    ((actualPaletteTraceAllProgram palette
      signatureEncoding).run
        (((R.routedLastPairCappedFoldProgram signatureEncoding).run
          ((cap, initial.asAnyWidth),
            schedule.stepRouteTables)).2)).val.evaluate Fin.elim0 =
      schedule.physicalStepScalar R *
        ∑ assignment : Fin 0 → Domain d,
          schedule.applyTable table assignment := by
  dsimp only
  obtain ⟨final, hrun, hmatrix⟩ :=
    R.routedLastPairCappedScheduleFold_exact_of_budgets
      signatureEncoding schedule table initial hdiagonal
        initialBudget hinitial
  rw [hrun]
  have hpure : schedule.physicalStepTable R table =
      fun assignment => schedule.physicalStepScalar R *
        schedule.applyTable table assignment := by
    rw [schedule.physicalStepTable_eq_applyTable_terminal R table]
    funext assignment
    have hterminal :
        assignment ∘ schedule.terminalPermutation.symm =
          assignment := by
      funext index
      exact Fin.elim0 index
    rw [hterminal]
  have hmatrix' : final.val.operatorMatrix =
      schedule.physicalStepScalar R •
        Matrix.diagonal (schedule.applyTable table) := by
    rw [hmatrix, hpure]
    classical
    ext row column
    by_cases h : row = column
    · subst column
      simp only [Matrix.diagonal_apply, ite_true,
        Matrix.smul_apply, smul_eq_mul]
    · simp only [Matrix.diagonal_apply, ite_eq_right h,
        Matrix.smul_apply, smul_zero]
  exact actualPaletteTraceAllProgram_diagonal_value
    palette signatureEncoding final.asAnyWidth
      (schedule.applyTable table)
      (schedule.physicalStepScalar R) hmatrix'

end SymPlGH.Bridge
