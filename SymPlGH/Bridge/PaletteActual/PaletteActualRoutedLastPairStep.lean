module

public import SymPlGH.Bridge.PaletteActual.PaletteActualNumericRouteRowTable
public import SymPlGH.Bridge.PaletteActual.PaletteActualLastPairCappedFold
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableInverseWriter
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableDiagonalSandwichMatrix

/-!
# One physically routed repeated-scope identification

A source-paid permutation table and unary width route the current
actual diagonal through the fixed weighted crossing. The inverse
writer reverses that exact route using the fixed projective reciprocal
crossing. The resulting diagonal is fed into the total physical
last-pair step. All gadget construction is standard TM2 composition;
the semantic matrix theorem is separate.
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

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- Produce the actual inverse of the same encoded permutation route. -/
noncomputable def FixedActualCSPRoutingResources.routedLastPairInverseProgram
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (ActualPaletteAnyWidthOperator palette ×
        (FinitePermutationTable × ℕ))
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)
        (prodBitEncoding finitePermutationTableBitEncoding
          unaryNatBitEncoding))
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let T := finitePermutationTableBitEncoding
  let N := unaryNatBitEncoding
  let TN := prodBitEncoding T N
  exact (projectSecond N A).comp
    ((actualPermutationTableInverseWriter palette
      signatureEncoding R.inverseCrossing
        R.inverseCrossing.val.itemCount).comp
          (projectSecond A TN))

/-- The inverse last-pair step composes with the inverse permutation operator. -/
@[simp] theorem FixedActualCSPRoutingResources.routedLastPairInverseProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (current : ActualPaletteAnyWidthOperator palette)
    (table : FinitePermutationTable)
    (width : ℕ) :
    (R.routedLastPairInverseProgram signatureEncoding).run
        (current, (table, width)) =
      ((actualPermutationTableInverseWriter palette
        signatureEncoding R.inverseCrossing
          R.inverseCrossing.val.itemCount).run
            (table, width)).2 := by
  rfl

/-- Assemble the two costed route programs around the current code. -/
noncomputable def FixedActualCSPRoutingResources.routedLastPairSandwichProgram
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (ActualPaletteAnyWidthOperator palette ×
        (FinitePermutationTable × ℕ))
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)
        (prodBitEncoding finitePermutationTableBitEncoding
          unaryNatBitEncoding))
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let T := finitePermutationTableBitEncoding
  let N := unaryNatBitEncoding
  let TN := prodBitEncoding T N
  let Input := prodBitEncoding A TN
  let current : Program _ _ Input A := projectFirst A TN
  let tableWidth : Program _ _ Input TN := projectSecond A TN
  let crossing : Program _ _ Input A :=
    constant Input A R.crossing.asAnyWidth
  let localBudget : Program _ _ Input N :=
    constant Input N R.crossing.val.itemCount
  let routeSource := (tableWidth.fanout crossing).fanout localBudget
  exact (actualPermutationTableDiagonalSandwichProgram palette
    signatureEncoding).comp
      ((routeSource.fanout current).fanout
        (R.routedLastPairInverseProgram signatureEncoding))

/-- The routed last-pair program prints the sandwich of the routing permutation, the identification
    and its inverse. -/
@[simp] theorem FixedActualCSPRoutingResources.routedLastPairSandwichProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (current : ActualPaletteAnyWidthOperator palette)
    (table : FinitePermutationTable)
    (width : ℕ) :
    (R.routedLastPairSandwichProgram signatureEncoding).run
        (current, (table, width)) =
      (actualPermutationTableDiagonalSandwichProgram palette
        signatureEncoding).run
          (((((table, width), R.crossing.asAnyWidth),
            R.crossing.val.itemCount), current),
            ((actualPermutationTableInverseWriter palette
              signatureEncoding R.inverseCrossing
                R.inverseCrossing.val.itemCount).run
                  (table, width)).2) := by
  change (actualPermutationTableDiagonalSandwichProgram palette
    signatureEncoding).run
      (((((table, width), R.crossing.asAnyWidth),
        R.crossing.val.itemCount), current),
        (R.routedLastPairInverseProgram signatureEncoding).run
          (current, (table, width))) = _
  rw [R.routedLastPairInverseProgram_run]

/-- One total routed-and-shrunk actual operator machine. Its source
contains the evolving complete gadget, the numeric permutation table
and a redundant unary width. All fixed palette resources are compiled
constants. -/
noncomputable def FixedActualCSPRoutingResources.routedLastPairStepProgram
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (ActualPaletteAnyWidthOperator palette ×
        (FinitePermutationTable × ℕ))
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)
        (prodBitEncoding finitePermutationTableBitEncoding
          unaryNatBitEncoding))
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let T := finitePermutationTableBitEncoding
  let N := unaryNatBitEncoding
  let TN := prodBitEncoding T N
  let Input := prodBitEncoding A TN
  let sandwich := R.routedLastPairSandwichProgram
    signatureEncoding
  let marker : Program _ _ Input unitBitEncoding :=
    constant Input unitBitEncoding ()
  exact (actualPaletteLastPairStepProgram palette signatureEncoding
    R.crossing R.inverseCurl).comp (sandwich.fanout marker)

/-- Compose an exact sandwich run with the subsequent physical
identification without normalizing either program's internal code. -/
theorem FixedActualCSPRoutingResources.routedLastPairStepProgram_run_of_sandwich
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (current : ActualPaletteAnyWidthOperator palette)
    (table : FinitePermutationTable)
    (width : ℕ)
    (routed final : ActualPaletteAnyWidthOperator palette)
    (hroute :
      (R.routedLastPairSandwichProgram signatureEncoding).run
        (current, (table, width)) = routed)
    (hfinal :
      (actualPaletteLastPairStepProgram palette signatureEncoding
        R.crossing R.inverseCurl).run (routed, ()) = final) :
    (R.routedLastPairStepProgram signatureEncoding).run
      (current, (table, width)) = final := by
  simpa only [routedLastPairStepProgram, Program.comp_run,
    Program.fanout_run, constant_run, hroute] using hfinal

end SymPlGH.Bridge
