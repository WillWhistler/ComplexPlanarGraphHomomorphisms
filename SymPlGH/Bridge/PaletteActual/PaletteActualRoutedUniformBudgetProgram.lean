module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairUniformBudget
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.Constant
public import Mathlib.Tactic.Ring

/-!
# Unary computation of a source-width route budget

The physical crossing and curl gadgets are fixed resources. Their item
counts are constants in the standard TM2 program. The supplied unary
source width pays for the quadratic number of routed crossings.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- Compute the structural item budget for one routed identification
from the unary source width. -/
noncomputable def FixedActualCSPRoutingResources.routedUniformItemBudgetProgram
    (R : FixedActualCSPRoutingResources palette L) :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding := by
  let U := unaryNatBitEncoding
  let width : Program _ _ U U := Program.identity U
  let one : Program _ _ U U := constant U U 1
  let crossing : Program _ _ U U :=
    constant U U R.crossing.val.itemCount
  let inverseCrossing : Program _ _ U U :=
    constant U U R.inverseCrossing.val.itemCount
  let inverseCurl : Program _ _ U U :=
    constant U U R.inverseCurl.val.itemCount
  let twiceWidth := addUnary.comp (width.fanout width)
  let fourWidth := addUnary.comp (twiceWidth.fanout twiceWidth)
  let eightWidth := addUnary.comp (fourWidth.fanout fourWidth)
  let twiceWidthPlusOne := addUnary.comp (twiceWidth.fanout one)
  let word := mulUnary.comp (width.fanout twiceWidthPlusOne)
  let forwardCost := addUnary.comp
    (fourWidth.fanout
      (mulUnary.comp
        (word.fanout (addUnary.comp
          (fourWidth.fanout crossing)))))
  let inverseCost := addUnary.comp
    (fourWidth.fanout
      (mulUnary.comp
        (word.fanout (addUnary.comp
          (fourWidth.fanout inverseCrossing)))))
  let routeCost := addUnary.comp (forwardCost.fanout inverseCost)
  let closeCost := addUnary.comp
    ((addUnary.comp (eightWidth.fanout crossing)).fanout
      inverseCurl)
  exact addUnary.comp (routeCost.fanout closeCost)

/-- The program computes the same budget used in the prefix bound. -/
theorem FixedActualCSPRoutingResources.routedUniformItemBudgetProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (sourceWidth : ℕ) :
    R.routedUniformItemBudgetProgram.run sourceWidth =
      R.routedUniformItemBudget sourceWidth := by
  simp only [routedUniformItemBudgetProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    constant_run, addUnary_run, mulUnary_run]
  unfold routedUniformItemBudget
  ring

end SymPlGH.Bridge
