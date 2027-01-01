module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedCappedTerminal
public import SymPlGH.Bridge.PaletteActual.PaletteActualClosedLabelOfficial

/-!
# Official scalar recovery for complete physical routed schedules

The source-paid physical route produces an actual closed gadget. A
labelled closed source for exactly that gadget gives an official planar
fixed-palette query. The equality hypothesis keeps the supplied labels
and actual gadget tied to the computed route; it does not identify an
abstract scalar with an actual gadget.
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

/-- Positive final width: the official query, its free circles, and
the explicitly invertible physical route scalar recover the complete
abstract identified sum. The route, closure, and query writer are all
standard-TM2 programs on their stated sources. -/
theorem FixedActualCSPRoutingResources.routedCappedTerminal_official_value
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
      (actualPaletteTraceAllProgram P.palette signatureEncoding).run
        ((R.routedCappedTerminalProgram signatureEncoding).run
          (((actualPaletteWordPrefixCap P.palette
              signatureEncoding source initialBudget
              (R.routedUniformItemBudget source)
              schedule.identificationCount,
            initial.asAnyWidth), schedule.stepRouteTables),
            ⟨n, (schedule.terminalPermutation :
              Fin (n + 1) → Fin (n + 1))⟩))) :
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
  have hphysical :=
    R.routedCappedTerminal_closed_value signatureEncoding
      n schedule table initial hdiagonal
        initialBudget hinitial
  dsimp only at hphysical
  rw [← hlabelled] at hphysical
  exact hphysical.symm.trans
    (labelledActualClosedOfficialQueryProgram_value P
      signatureEncoding labelled)

/-- Final width zero: no physical terminal permutation is used. The
fold-only actual closed gadget still has its exact labelled official
query and free-circle factor. -/
theorem FixedActualCSPRoutingResources.routedCappedZero_official_value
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
      (actualPaletteTraceAllProgram P.palette signatureEncoding).run
        (((R.routedLastPairCappedFoldProgram
          signatureEncoding).run
            ((actualPaletteWordPrefixCap P.palette
                signatureEncoding source initialBudget
                (R.routedUniformItemBudget source)
                schedule.identificationCount,
              initial.asAnyWidth),
              schedule.stepRouteTables)).2)) :
    schedule.physicalStepScalar R *
        ∑ assignment : Fin 0 → Domain d,
          schedule.applyTable table assignment =
      (d : P.K) ^ labelled.val.1.val.shape.circles *
        holant P.palette
          ((labelledActualClosedOfficialQueryProgram P
            signatureEncoding).run labelled).val := by
  have hphysical :=
    R.routedCappedZero_closed_value signatureEncoding
      schedule table initial hdiagonal
        initialBudget hinitial
  dsimp only at hphysical
  rw [← hlabelled] at hphysical
  exact hphysical.symm.trans
    (labelledActualClosedOfficialQueryProgram_value P
      signatureEncoding labelled)

end SymPlGH.Bridge
