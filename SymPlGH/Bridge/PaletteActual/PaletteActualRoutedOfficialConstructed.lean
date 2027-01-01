module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedFullLabelledSource

/-!
# Constructed official query for a typed physical route

The complete actual closed gadget and its matching palette labels are
computed by separate standard-TM2 programs. Their chosen-certificate
proof gives an official fixed-palette query. The exact scalar equation
retains both the invertible route factors and the free-circle factor.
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

/-- Positive final width: an actual chosen route has a constructed
matching labelled source and an official query satisfying the complete
identified-sum equation. -/
theorem FixedActualCSPRoutingResources.exists_routedFullOfficialValue
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    {source : ℕ} (n : ℕ)
    (schedule : DiagonalIdentificationSchedule source (n + 1))
    (table : (Fin source → Domain d) → P.K)
    (initial : ChosenActualFixedWidthOperator P.palette source)
    (hdiagonal : initial.actual.val.operatorMatrix =
      Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.actual.val.itemCount ≤ initialBudget) :
    let terminal : FinitePermutationTable :=
      ⟨n, (schedule.terminalPermutation :
        Fin (n + 1) → Fin (n + 1))⟩
    ∃ labelled : LabelledActualClosedSource P,
      labelled.val.1 =
        (actualRoutedAutoTerminalClosedProgram P
          signatureEncoding R).run
            (((initialBudget, initial.actual.asAnyWidth),
              schedule.stepRouteTables), terminal) ∧
      labelled.val.2 =
        R.routedFullLabelBytesProgram.run
          ((initial.labelWords, schedule.stepRouteTables),
            terminal) ∧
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
  dsimp only
  obtain ⟨labelled, hclosed, hbytes⟩ :=
    R.exists_routedFullLabelledSource P signatureEncoding
      n schedule table initial hdiagonal initialBudget hinitial
  refine ⟨labelled, hclosed, hbytes, ?_⟩
  exact R.routedAutoTerminal_official_value
    P signatureEncoding n schedule table initial.actual
      hdiagonal initialBudget hinitial labelled hclosed

/-- Final width zero: the official query is built from the capped
shrinking fold and its computed labels, with no terminal permutation. -/
theorem FixedActualCSPRoutingResources.exists_routedZeroOfficialValue
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    {source : ℕ}
    (schedule : DiagonalIdentificationSchedule source 0)
    (table : (Fin source → Domain d) → P.K)
    (initial : ChosenActualFixedWidthOperator P.palette source)
    (hdiagonal : initial.actual.val.operatorMatrix =
      Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.actual.val.itemCount ≤ initialBudget) :
    ∃ labelled : LabelledActualClosedSource P,
      labelled.val.1 =
        (actualRoutedAutoZeroClosedProgram P
          signatureEncoding R).run
            ((initialBudget, initial.actual.asAnyWidth),
              schedule.stepRouteTables) ∧
      labelled.val.2 =
        R.routedZeroLabelBytesProgram.run
          (initial.labelWords, schedule.stepRouteTables) ∧
      schedule.physicalStepScalar R *
          ∑ assignment : Fin 0 → Domain d,
            schedule.applyTable table assignment =
        (d : P.K) ^ labelled.val.1.val.shape.circles *
          holant P.palette
            ((labelledActualClosedOfficialQueryProgram P
              signatureEncoding).run labelled).val := by
  obtain ⟨labelled, hclosed, hbytes⟩ :=
    R.exists_routedZeroLabelledSource P signatureEncoding
      schedule table initial hdiagonal initialBudget hinitial
  refine ⟨labelled, hclosed, hbytes, ?_⟩
  exact R.routedAutoZero_official_value
    P signatureEncoding schedule table initial.actual
      hdiagonal initialBudget hinitial labelled hclosed

end SymPlGH.Bridge
