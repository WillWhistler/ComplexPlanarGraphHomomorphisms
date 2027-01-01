module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedAutoCappedFold
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedOfficialScalar

/-!
# Costed automatically capped route and verified official recovery

The physical route and closure are one composition of standard-TM2
programs. The official query is produced by the separately costed
labelled closed-gadget program. An explicit equality connects its
source gadget to the computed route; this preserves the distinction
between the actual gadget and the abstract identified scalar.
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

/-- Automatically compute the cap, perform the physical shrinking
fold, then apply the final actual same-width permutation. -/
noncomputable def FixedActualCSPRoutingResources.routedAutoCappedTerminalProgram
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (((ℕ × ActualPaletteAnyWidthOperator palette) ×
        List FinitePermutationTable) × FinitePermutationTable)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (inputEncoding
          (prodBitEncoding unaryNatBitEncoding
            (actualPaletteAnyWidthOperatorBitEncoding palette
              signatureEncoding))
          finitePermutationTableBitEncoding)
        finitePermutationTableBitEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let U := unaryNatBitEncoding
  let T := finitePermutationTableBitEncoding
  let FoldInput := inputEncoding (prodBitEncoding U A) T
  let Source := prodBitEncoding FoldInput T
  let foldInput : Program _ _ Source FoldInput :=
    projectFirst FoldInput T
  let terminal : Program _ _ Source T :=
    projectSecond FoldInput T
  let folded := (R.routedAutoCappedFoldProgram
    signatureEncoding).comp foldInput
  let current := (projectSecond U A).comp folded
  exact (R.routedTerminalTableProgram signatureEncoding).comp
    (current.fanout terminal)

/-- The terminal program consumes precisely the actual output of the
automatically capped shrinking fold. -/
theorem FixedActualCSPRoutingResources.routedAutoCappedTerminalProgram_run_stage
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (foldInput : (ℕ × ActualPaletteAnyWidthOperator palette) ×
      List FinitePermutationTable)
    (terminal : FinitePermutationTable) :
    (R.routedAutoCappedTerminalProgram signatureEncoding).run
        (foldInput, terminal) =
      (R.routedTerminalTableProgram signatureEncoding).run
        (((R.routedAutoCappedFoldProgram
          signatureEncoding).run foldInput).2, terminal) := rfl

/-- The automatic terminal client is exactly the earlier capped
terminal client with its polynomial cap computed from source bytes. -/
theorem FixedActualCSPRoutingResources.routedAutoCappedTerminalProgram_run
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (initialBudget : ℕ)
    (initial : ActualPaletteAnyWidthOperator palette)
    (tables : List FinitePermutationTable)
    (terminal : FinitePermutationTable) :
    (R.routedAutoCappedTerminalProgram signatureEncoding).run
        (((initialBudget, initial), tables), terminal) =
      (R.routedCappedTerminalProgram signatureEncoding).run
        ((((actualPaletteWordPrefixCap palette
              signatureEncoding initial.val.1 initialBudget
              (R.routedUniformItemBudget initial.val.1)
              tables.length,
            initial), tables), terminal)) := by
  rw [R.routedAutoCappedTerminalProgram_run_stage]
  rw [R.routedAutoCappedFoldProgram_run]
  rw [R.routedCappedTerminalProgram_run]

/-- A standard-TM2 program producing the closed actual gadget after
the positive-width physical terminal route. -/
noncomputable def actualRoutedAutoTerminalClosedProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program
      (((ℕ × ActualPaletteAnyWidthOperator P.palette) ×
        List FinitePermutationTable) × FinitePermutationTable)
      (ActualPaletteClosedGadget P.palette)
      (prodBitEncoding
        (inputEncoding
          (prodBitEncoding unaryNatBitEncoding
            (actualPaletteAnyWidthOperatorBitEncoding P.palette
              signatureEncoding))
          finitePermutationTableBitEncoding)
        finitePermutationTableBitEncoding)
      (actualPaletteClosedGadgetBitEncoding P.palette
        signatureEncoding) :=
  (actualPaletteTraceAllProgram P.palette signatureEncoding).comp
    (R.routedAutoCappedTerminalProgram signatureEncoding)

/-- At width zero, close the automatically capped shrinking fold
directly; no terminal permutation is requested. -/
noncomputable def actualRoutedAutoZeroClosedProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program
      ((ℕ × ActualPaletteAnyWidthOperator P.palette) ×
        List FinitePermutationTable)
      (ActualPaletteClosedGadget P.palette)
      (inputEncoding
        (prodBitEncoding unaryNatBitEncoding
          (actualPaletteAnyWidthOperatorBitEncoding P.palette
            signatureEncoding))
        finitePermutationTableBitEncoding)
      (actualPaletteClosedGadgetBitEncoding P.palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding P.palette
    signatureEncoding
  let folded := R.routedAutoCappedFoldProgram signatureEncoding
  let current := (projectSecond unaryNatBitEncoding A).comp folded
  exact (actualPaletteTraceAllProgram P.palette
    signatureEncoding).comp current

/-- Exact run of the complete positive-width physical route and
closure, expressed through the capped terminal client. -/
theorem actualRoutedAutoTerminalClosedProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (R : FixedActualCSPRoutingResources P.palette L)
    (initialBudget : ℕ)
    (initial : ActualPaletteAnyWidthOperator P.palette)
    (tables : List FinitePermutationTable)
    (terminal : FinitePermutationTable) :
    (actualRoutedAutoTerminalClosedProgram P
      signatureEncoding R).run
        (((initialBudget, initial), tables), terminal) =
      (actualPaletteTraceAllProgram P.palette
        signatureEncoding).run
          ((R.routedCappedTerminalProgram signatureEncoding).run
            ((((actualPaletteWordPrefixCap P.palette
                signatureEncoding initial.val.1 initialBudget
                (R.routedUniformItemBudget initial.val.1)
                tables.length,
              initial), tables), terminal))) := by
  change (actualPaletteTraceAllProgram P.palette
    signatureEncoding).run
      ((R.routedAutoCappedTerminalProgram signatureEncoding).run
        (((initialBudget, initial), tables), terminal)) = _
  rw [R.routedAutoCappedTerminalProgram_run]

/-- Exact run of the width-zero physical fold and closure, with the
same automatically computed cap. -/
theorem actualRoutedAutoZeroClosedProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (R : FixedActualCSPRoutingResources P.palette L)
    (initialBudget : ℕ)
    (initial : ActualPaletteAnyWidthOperator P.palette)
    (tables : List FinitePermutationTable) :
    (actualRoutedAutoZeroClosedProgram P
      signatureEncoding R).run
        ((initialBudget, initial), tables) =
      (actualPaletteTraceAllProgram P.palette
        signatureEncoding).run
          (((R.routedLastPairCappedFoldProgram
            signatureEncoding).run
              ((actualPaletteWordPrefixCap P.palette
                  signatureEncoding initial.val.1 initialBudget
                  (R.routedUniformItemBudget initial.val.1)
                  tables.length,
                initial), tables)).2) := by
  change (actualPaletteTraceAllProgram P.palette
    signatureEncoding).run
      (((R.routedAutoCappedFoldProgram signatureEncoding).run
        ((initialBudget, initial), tables)).2) = _
  rw [R.routedAutoCappedFoldProgram_run]

/-- Verified composition of the costed physical positive-width route
and the costed official labelled query. Its equality premise says that
the supplied labelled actual gadget is exactly the first program's
output; palette labels are separately supplied in that source. -/
theorem FixedActualCSPRoutingResources.routedAutoTerminal_official_value
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (R : FixedActualCSPRoutingResources P.palette L)
    {source : ℕ} (n : ℕ)
    (schedule : DiagonalIdentificationSchedule source (n + 1))
    (table : (Fin source → Domain d) → P.K)
    (initial : ActualPaletteFixedWidthOperator P.palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.val.itemCount ≤ initialBudget)
    (labelled : LabelledActualClosedSource P)
    (hlabelled : labelled.val.1 =
      (actualRoutedAutoTerminalClosedProgram P
        signatureEncoding R).run
          (((initialBudget, initial.asAnyWidth),
            schedule.stepRouteTables),
            ⟨n, (schedule.terminalPermutation :
              Fin (n + 1) → Fin (n + 1))⟩)) :
    ((R.inverseCrossingScalar ^
      (adjacentWordOfTable n
        schedule.terminalPermutation).length : P.Kˣ) : P.K) *
      schedule.physicalStepScalar R *
        ∑ assignment : Fin (n + 1) → Domain d,
          schedule.applyTable table assignment =
      (d : P.K) ^ labelled.val.1.val.shape.circles *
        holant P.palette
          ((labelledActualClosedOfficialQueryProgram P
            signatureEncoding).run labelled).val := by
  have hrun := actualRoutedAutoTerminalClosedProgram_run
    P signatureEncoding R initialBudget initial.asAnyWidth
      schedule.stepRouteTables
        (⟨n, (schedule.terminalPermutation :
          Fin (n + 1) → Fin (n + 1))⟩)
  have hmatch := hlabelled.trans hrun
  rw [schedule.stepRouteTables_length] at hmatch
  exact R.routedCappedTerminal_official_value
    P signatureEncoding n schedule table initial hdiagonal
      initialBudget hinitial labelled hmatch

/-- Verified composition at width zero, where the physical terminal
route is absent. -/
theorem FixedActualCSPRoutingResources.routedAutoZero_official_value
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (R : FixedActualCSPRoutingResources P.palette L)
    {source : ℕ}
    (schedule : DiagonalIdentificationSchedule source 0)
    (table : (Fin source → Domain d) → P.K)
    (initial : ActualPaletteFixedWidthOperator P.palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.val.itemCount ≤ initialBudget)
    (labelled : LabelledActualClosedSource P)
    (hlabelled : labelled.val.1 =
      (actualRoutedAutoZeroClosedProgram P
        signatureEncoding R).run
          ((initialBudget, initial.asAnyWidth),
            schedule.stepRouteTables)) :
    schedule.physicalStepScalar R *
        ∑ assignment : Fin 0 → Domain d,
          schedule.applyTable table assignment =
      (d : P.K) ^ labelled.val.1.val.shape.circles *
        holant P.palette
          ((labelledActualClosedOfficialQueryProgram P
            signatureEncoding).run labelled).val := by
  have hrun := actualRoutedAutoZeroClosedProgram_run
    P signatureEncoding R initialBudget initial.asAnyWidth
      schedule.stepRouteTables
  have hmatch := hlabelled.trans hrun
  rw [schedule.stepRouteTables_length] at hmatch
  exact R.routedCappedZero_official_value
    P signatureEncoding schedule table initial hdiagonal
      initialBudget hinitial labelled hmatch

end SymPlGH.Bridge
