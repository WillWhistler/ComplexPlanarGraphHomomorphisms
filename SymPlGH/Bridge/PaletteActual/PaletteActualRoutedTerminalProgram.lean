module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairScalar

/-!
# Same-width physical terminal permutation

After all repeated-coordinate identifications, a typed schedule may
retain one bijection of the surviving wires. This costed client uses
the reciprocal-crossing sandwich and obtains its redundant
unary width from the current actual operator code.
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

/-- One total same-width actual permutation sandwich, with complete
finite table and current actual code as its source. -/
noncomputable def FixedActualCSPRoutingResources.routedTerminalTableProgram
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
  exact (R.routedLastPairSandwichProgram signatureEncoding).comp
    (current.fanout (table.fanout width))

/-- The terminal program prints the same-width terminal permutation after the current operator. -/
@[simp] theorem FixedActualCSPRoutingResources.routedTerminalTableProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (current : ActualPaletteAnyWidthOperator palette)
    (table : FinitePermutationTable) :
    (R.routedTerminalTableProgram signatureEncoding).run
        (current, table) =
      (R.routedLastPairSandwichProgram signatureEncoding).run
        (current, (table, current.val.1)) := by
  simp only [routedTerminalTableProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run]
  congr 1

end SymPlGH.Bridge
