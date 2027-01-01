module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Exact one- and two-variable Boolean quadratic blocks

These are the phase-sensitive blocks in the symplectic reduction of a
`ℤ/4ℤ`-linear phase times a Boolean quadratic sign. The identities
hold in any commutative ring; the distinguished fourth root of unity
is supplied, rather than chosen by the module.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {K : Type*} [CommRing K]

/-- A `ℤ/4ℤ` phase coefficient, evaluated at a supplied element. -/
def fourthPhase (ι : K) (a : ZMod 4) : K := ι ^ a.val

/-- The phase contributed by one Boolean variable. -/
def booleanLinearPhase (ι : K) (a : ZMod 4) (x : Bool) : K :=
  if x then fourthPhase ι a else 1

/-- The Gauss-sum block for a hyperbolic quadratic term `xy`. -/
def booleanHyperbolicBlock (ι : K) (a b : ZMod 4) : K :=
  ∑ x : Bool, ∑ y : Bool,
    booleanLinearPhase ι a x * booleanLinearPhase ι b y *
      (if x && y then -1 else 1)

/-- Exact two-variable block identity, before any fourth-root relation
is imposed. This preserves its phase, including cancellation cases. -/
theorem booleanHyperbolicBlock_eq (ι : K) (a b : ZMod 4) :
    booleanHyperbolicBlock ι a b =
      (1 + fourthPhase ι b) +
        fourthPhase ι a * (1 - fourthPhase ι b) := by
  simp [booleanHyperbolicBlock, booleanLinearPhase]
  ring

/-- The fourth-root phase of `0` is one. -/
@[simp] theorem fourthPhase_zero (ι : K) :
    fourthPhase ι (0 : ZMod 4) = 1 := by
  simp [fourthPhase]

/-- The fourth-root phase of `1` is `ι`. -/
@[simp] theorem fourthPhase_one (ι : K) :
    fourthPhase ι (1 : ZMod 4) = ι := by
  have hval : (1 : ZMod 4).val = 1 := by decide
  simp [fourthPhase, hval]

/-- The fourth-root phase of `2` is `-1`. -/
theorem fourthPhase_two (ι : K) (hι : ι ^ 2 = -1) :
    fourthPhase ι (2 : ZMod 4) = -1 := by
  have hval : (2 : ZMod 4).val = 2 := by decide
  simpa [fourthPhase, hval] using hι

/-- The fourth-root phase of `3` is `-ι`. -/
theorem fourthPhase_three (ι : K) (hι : ι ^ 2 = -1) :
    fourthPhase ι (3 : ZMod 4) = -ι := by
  have hval : (3 : ZMod 4).val = 3 := by decide
  calc
    fourthPhase ι (3 : ZMod 4) = ι ^ 3 := by simp [fourthPhase, hval]
    _ = ι ^ 2 * ι := by ring
    _ = -ι := by rw [hι]; ring

end SymPlGH.Core
