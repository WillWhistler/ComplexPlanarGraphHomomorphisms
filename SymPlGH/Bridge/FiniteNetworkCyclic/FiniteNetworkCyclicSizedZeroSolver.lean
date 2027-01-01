module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedValidityProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Zero-variable branch of the dimension-paid cyclic solver

For any fixed positive modulus, a zero-variable system has one
candidate vector, `[]`. The standard-TM2 program checks the numeric
system and every target, then prints the canonical singleton coset
or `none`.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSizedZeroSolver.N := natBitEncoding
open FiniteNetworkCyclicSizedZeroSolver
abbrev FiniteNetworkCyclicSizedZeroSolver.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicSizedZeroSolver.Terms := listBitEncoding Pair
abbrev FiniteNetworkCyclicSizedZeroSolver.Equation := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSizedZeroSolver.Equations := listBitEncoding Equation

/-- Check whether one numeric equation has target zero. -/
noncomputable def cyclicRowTargetZeroProgram :
    Program (List (ℕ × ℕ) × ℕ) Bool Equation
      boolBitEncoding := by
  let target : Program _ ℕ Equation N :=
    projectSecond Terms N
  let zero : Program _ ℕ Equation N :=
    constant Equation N 0
  exact equal.comp (target.fanout zero)

/-- The target zero test checks that the target is zero. -/
@[simp] theorem cyclicRowTargetZeroProgram_run
    (row : List (ℕ × ℕ) × ℕ) :
    cyclicRowTargetZeroProgram.run row =
      decide (row.2 = 0) := by
  simp [cyclicRowTargetZeroProgram]

/-- Check the physical row list for zero targets. -/
noncomputable def cyclicAllTargetsZeroProgram :
    Program (List (List (ℕ × ℕ) × ℕ)) Bool
      Equations boolBitEncoding :=
  allBoolFramedListProgram.comp
    (mapFramedList cyclicRowTargetZeroProgram)

/-- The unique canonical zero-dimensional coset word. -/
def zeroVariableCoset : CosetWord :=
  (0, ([], []))

/-- A complete standard-TM2 solver for the zero-variable branch.
Its behavior on positive-dimensional systems is `none`. -/
noncomputable def cyclicSizedZeroSolverProgram
    (modulus : ℕ) :
    Program SystemWord (Option CosetWord)
      sizedSystemEncoding
      (optionBitEncoding cosetEncoding) := by
  let In := sizedSystemEncoding
  let countUnary : Program _ ℕ In
      unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Equations
  let count : Program _ ℕ In N :=
    unaryToBinary.comp countUnary
  let zero : Program _ ℕ In N :=
    constant In N 0
  let countZero : Program _ Bool In boolBitEncoding :=
    equal.comp (count.fanout zero)
  let valid : Program _ Bool In boolBitEncoding :=
    cyclicSizedSystemValidProgram modulus
  let rows : Program _ (List (List (ℕ × ℕ) × ℕ))
      In Equations :=
    projectSecond unaryNatBitEncoding Equations
  let targetsZero : Program _ Bool In boolBitEncoding :=
    cyclicAllTargetsZeroProgram.comp rows
  let accepted : Program _ Bool In boolBitEncoding :=
    andBoolProgram.comp
      ((andBoolProgram.comp
        (countZero.fanout valid)).fanout targetsZero)
  let yes : Program _ (Option CosetWord) In
      (optionBitEncoding cosetEncoding) :=
    constant In (optionBitEncoding cosetEncoding)
      (some zeroVariableCoset)
  let no : Program _ (Option CosetWord) In
      (optionBitEncoding cosetEncoding) :=
    constant In (optionBitEncoding cosetEncoding) none
  exact (selectByBool (optionBitEncoding cosetEncoding)).comp
    (accepted.fanout (yes.fanout no))

/-- The zero solver returns the empty coset on valid systems with no variables and all targets
    zero, and `none` otherwise. -/
@[simp] theorem cyclicSizedZeroSolverProgram_run
    (modulus : ℕ) (system : SystemWord) :
    (cyclicSizedZeroSolverProgram modulus).run system =
      if decide (system.1 = 0) &&
          (cyclicSizedSystemValidProgram modulus).run system &&
          cyclicAllTargetsZeroProgram.run system.2
      then some zeroVariableCoset else none := by
  simp [cyclicSizedZeroSolverProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
