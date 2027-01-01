module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairMatrix
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicCertifiedRouteTranscript
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Source-paid fold of routed physical identifications

Each list entry is a complete finite permutation table. The current
actual operator itself supplies the redundant unary width required by
the routed step, so the framed table list and evolving actual code pay
for every route. A unary cap bounds each intermediate actual code and
makes the threaded-list host unconditional on all inputs.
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

/-- One total physical routed identification consumes one finite
permutation table and obtains the redundant unary width from its
current actual operator code. -/
noncomputable def FixedActualCSPRoutingResources.routedLastPairTableStepProgram
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (ActualPaletteAnyWidthOperator palette ×
        FinitePermutationTable)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)
        finitePermutationTableBitEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let T := finitePermutationTableBitEncoding
  let AT := prodBitEncoding A T
  let current : Program _ _ AT A := projectFirst A T
  let table : Program _ _ AT T := projectSecond A T
  let width : Program _ _ AT unaryNatBitEncoding :=
    ((anyWidthOperatorWidthProgram signatureEncoding).comp
      (Program.eraseSubtype
        (anyWidthOperatorBitEncoding signatureEncoding) _)).comp
          current
  exact (R.routedLastPairStepProgram signatureEncoding).comp
    (current.fanout (table.fanout width))

/-- The routed last pair step program computes one step of the fold. -/
@[simp] theorem FixedActualCSPRoutingResources.routedLastPairTableStepProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (current : ActualPaletteAnyWidthOperator palette)
    (table : FinitePermutationTable) :
    (R.routedLastPairTableStepProgram signatureEncoding).run
        (current, table) =
      (R.routedLastPairStepProgram signatureEncoding).run
        (current, (table, current.val.1)) := by
  simp only [routedLastPairTableStepProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run]
  congr 1

/-- The ordinary physical routed fold is hosted by the generic
source-paid capped threaded-list machine. -/
noncomputable def FixedActualCSPRoutingResources.routedLastPairCappedFoldProgram
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      ((ℕ × ActualPaletteAnyWidthOperator palette) ×
        List FinitePermutationTable)
      (ℕ × ActualPaletteAnyWidthOperator palette)
      (inputEncoding
        (cappedThreadStateEncoding
          (actualPaletteAnyWidthOperatorBitEncoding palette
            signatureEncoding))
        finitePermutationTableBitEncoding)
      (cappedThreadStateEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)) :=
  cappedThreadFold
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding)
    finitePermutationTableBitEncoding
    (R.routedLastPairTableStepProgram signatureEncoding)
    (actualPaletteAnyWidthWordReset palette)

/-- Under an explicit bound on every true prefix code, the cap branch
never fires and the routed physical fold is exact. -/
theorem FixedActualCSPRoutingResources.routedLastPairCappedFoldProgram_run_of_prefixBound
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (cap : ℕ)
    (initial : ActualPaletteAnyWidthOperator palette)
    (tables : List FinitePermutationTable)
    (hprefix : ∀ consumed remaining,
      tables = consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
          (stateAfter
            (R.routedLastPairTableStepProgram
              signatureEncoding).run initial consumed) ≤ cap) :
    (R.routedLastPairCappedFoldProgram signatureEncoding).run
      ((cap, initial), tables) =
      (cap, foldWords
        (R.routedLastPairTableStepProgram signatureEncoding).run
        (initial, tables)) :=
  cappedThreadFold_run_of_prefixBound
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding)
    finitePermutationTableBitEncoding
    (R.routedLastPairTableStepProgram signatureEncoding)
    (actualPaletteAnyWidthWordReset palette)
    initial cap tables hprefix

end SymPlGH.Bridge
