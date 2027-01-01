module

public import Mathlib.Computability.TuringMachine.Computable
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.Nat.Bitwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Small exact-run combinators for TM2 proofs

This module contains machine-independent constructors for bounded
state-transition runs.  It knows nothing about a particular TM2 program,
encoding, polynomial, or SymPlGH application.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2Run

/-- Package one successful transition as an exact one-step bounded run. -/
def evalsToInTimeOne
    {State : Type}
    (transition : State → Option State)
    {start finish : State}
    (step : transition start = some finish) :
    StateTransition.EvalsToInTime
      transition start (some finish) 1 where
  steps := 1
  evals_in_steps := by
    simpa [Function.iterate_one,
      Function.flip_def] using step
  steps_le_m := le_rfl

/-- Widen the public time allowance of a bounded run without changing its
actual execution trace. -/
def EvalsToInTime.mono
    {State : Type}
    {transition : State → Option State}
    {start : State}
    {finish : Option State}
    {firstBound secondBound : ℕ}
    (run :
      StateTransition.EvalsToInTime
        transition start finish firstBound)
    (hle : firstBound ≤ secondBound) :
    StateTransition.EvalsToInTime
      transition start finish secondBound where
  steps := run.steps
  evals_in_steps := run.evals_in_steps
  steps_le_m := run.steps_le_m.trans hle

end SymPlGH.Complexity.TM2Run
