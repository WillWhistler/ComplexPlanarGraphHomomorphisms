module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanCosets

/-!
# Costed Boolean one-variable cyclic solver

For a dimension-paid system with one variable over `ZMod 2`, the
standard-TM2 program validates the entire numeric input, checks both
candidate residues against every row, and prints the corresponding
canonical coset or `none`.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSizedBooleanOneSolver.N := natBitEncoding
open FiniteNetworkCyclicSizedBooleanOneSolver
abbrev FiniteNetworkCyclicSizedBooleanOneSolver.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicSizedBooleanOneSolver.Terms := listBitEncoding Pair
abbrev FiniteNetworkCyclicSizedBooleanOneSolver.Equation := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSizedBooleanOneSolver.Equations := listBitEncoding Equation

/-- The finite answer table for the two candidate feasibility bits.
The first bit tests zero and the second bit tests one. -/
def booleanOneVariableAnswer : Bool × Bool →
    Option CosetWord
  | (false, false) => none
  | (true, false) => some booleanZeroCoset
  | (false, true) => some booleanOneCoset
  | (true, true) => some booleanFullCoset

/-- A finite-control TM2 answer table for the one-variable Boolean
coset representation. -/
noncomputable def booleanOneVariableAnswerProgram :
    Program (Bool × Bool) (Option CosetWord)
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      (optionBitEncoding cosetEncoding) :=
  ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    (optionBitEncoding cosetEncoding)
    booleanOneVariableAnswer

/-- The answer program computes the one-variable answer. -/
@[simp] theorem booleanOneVariableAnswerProgram_run
    (bits : Bool × Bool) :
    booleanOneVariableAnswerProgram.run bits =
      booleanOneVariableAnswer bits := rfl

/-- One-variable solver branch over the fixed field `ZMod 2`.
Positive-dimensional systems with more than one variable return
`none`; the exact solver theorem is scoped to dimension one. -/
noncomputable def cyclicSizedBooleanOneSolverProgram :
    Program SystemWord (Option CosetWord)
      sizedSystemEncoding
      (optionBitEncoding cosetEncoding) := by
  let In := sizedSystemEncoding
  let unaryCount : Program _ ℕ In
      unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Equations
  let count : Program _ ℕ In N :=
    unaryToBinary.comp unaryCount
  let one : Program _ ℕ In N :=
    constant In N 1
  let countOne : Program _ Bool In boolBitEncoding :=
    equal.comp (count.fanout one)
  let valid : Program _ Bool In boolBitEncoding :=
    cyclicSizedSystemValidProgram 2
  let rows : Program _ (List (List (ℕ × ℕ) × ℕ))
      In Equations :=
    projectSecond unaryNatBitEncoding Equations
  let zeroAccepted : Program _ Bool In boolBitEncoding :=
    (cyclicOneVariableRowsProgram 2 0).comp rows
  let oneAccepted : Program _ Bool In boolBitEncoding :=
    (cyclicOneVariableRowsProgram 2 1).comp rows
  let answer : Program _ (Option CosetWord) In
      (optionBitEncoding cosetEncoding) :=
    booleanOneVariableAnswerProgram.comp
      (zeroAccepted.fanout oneAccepted)
  let guard : Program _ Bool In boolBitEncoding :=
    andBoolProgram.comp (countOne.fanout valid)
  let absent : Program _ (Option CosetWord) In
      (optionBitEncoding cosetEncoding) :=
    constant In (optionBitEncoding cosetEncoding) none
  exact (selectByBool
    (optionBitEncoding cosetEncoding)).comp
      (guard.fanout (answer.fanout absent))

/-- If the system has one variable and is valid modulo `2`, the solver returns the Boolean
    one-variable answer for its rows at the values `0` and `1`; otherwise it returns `none`. -/
@[simp] theorem cyclicSizedBooleanOneSolverProgram_run
    (system : SystemWord) :
    cyclicSizedBooleanOneSolverProgram.run system =
      if decide (system.1 = 1) &&
          (cyclicSizedSystemValidProgram 2).run system
      then booleanOneVariableAnswer
        ((cyclicOneVariableRowsProgram 2 0).run system.2,
          (cyclicOneVariableRowsProgram 2 1).run system.2)
      else none := by
  simp [cyclicSizedBooleanOneSolverProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
