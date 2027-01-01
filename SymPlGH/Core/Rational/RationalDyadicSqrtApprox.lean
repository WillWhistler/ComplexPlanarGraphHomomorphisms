module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.ConditionallyCompleteLattice.Group
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Dyadic square-root brackets for nonnegative rational values

Floor the rational radicand after multiplication by the square of a
power of two, then take an integer square root. The resulting dyadic
rational lies below the real square root by less than one grid step.
This file states the mathematical bracket; its source-paid machine and
readout theorem are in the structured and bridge modules.
-/

@[expose] public section

namespace SymPlGH.Core

/-- Integer numerator of the lower dyadic square-root bracket. -/
def rationalDyadicSqrtNumerator
    (value : ℚ) (precision : ℕ) : ℕ :=
  Nat.sqrt
    ⌊value * ((2 : ℚ) ^ precision) ^ 2⌋₊

/-- Lower dyadic rational bracket of a nonnegative square root. -/
def rationalDyadicSqrtLower
    (value : ℚ) (precision : ℕ) : ℚ :=
  (rationalDyadicSqrtNumerator value precision : ℚ) /
    (2 : ℚ) ^ precision

/-- The lower bracket is nonnegative. -/
theorem rationalDyadicSqrtLower_nonneg
    (value : ℚ) (precision : ℕ) :
    0 ≤ rationalDyadicSqrtLower value precision := by
  unfold rationalDyadicSqrtLower
  positivity

/-- The integer square root brackets the scaled rational radicand
between consecutive integer squares. -/
theorem rationalDyadicSqrtNumerator_sq_bounds
    (value : ℚ) (precision : ℕ)
    (hvalue : 0 ≤ value) :
    (rationalDyadicSqrtNumerator value precision : ℚ) ^ 2 ≤
        value * ((2 : ℚ) ^ precision) ^ 2 ∧
      value * ((2 : ℚ) ^ precision) ^ 2 <
        ((rationalDyadicSqrtNumerator value precision + 1 : ℕ) : ℚ) ^ 2 := by
  let scaled : ℚ :=
    value * ((2 : ℚ) ^ precision) ^ 2
  let count : ℕ := ⌊scaled⌋₊
  let root : ℕ := Nat.sqrt count
  have hscaled : 0 ≤ scaled := by
    dsimp [scaled]
    positivity
  have hfloorLower : (count : ℚ) ≤ scaled :=
    Nat.floor_le hscaled
  have hfloorUpper : scaled < (count : ℚ) + 1 :=
    Nat.lt_floor_add_one scaled
  have hrootLower : root ^ 2 ≤ count :=
    Nat.sqrt_le' count
  have hrootUpper : count < (root + 1) ^ 2 :=
    Nat.lt_succ_sqrt' count
  have hrootLowerQ : (root : ℚ) ^ 2 ≤ (count : ℚ) := by
    exact_mod_cast hrootLower
  have hrootUpperQ : (count : ℚ) + 1 ≤
      ((root + 1 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast Nat.succ_le_iff.mpr hrootUpper
  constructor
  · exact hrootLowerQ.trans hfloorLower
  · exact hfloorUpper.trans_le hrootUpperQ

/-- The real square root lies in the half-open dyadic interval
starting at the printed rational lower bracket. -/
theorem rationalDyadicSqrtLower_real_bounds
    (value : ℚ) (precision : ℕ)
    (hvalue : 0 ≤ value) :
    (rationalDyadicSqrtLower value precision : ℝ) ≤
        Real.sqrt (value : ℝ) ∧
      Real.sqrt (value : ℝ) <
        (rationalDyadicSqrtLower value precision : ℝ) +
          1 / (2 : ℝ) ^ precision := by
  let power : ℝ := (2 : ℝ) ^ precision
  let root : ℕ := rationalDyadicSqrtNumerator value precision
  have hpower : 0 < power := by
    dsimp [power]
    positivity
  have hvalueReal : 0 ≤ (value : ℝ) := by
    exact_mod_cast hvalue
  obtain ⟨hlowerQ, hupperQ⟩ :=
    rationalDyadicSqrtNumerator_sq_bounds
      value precision hvalue
  have hlowerR : (root : ℝ) ^ 2 ≤
      (value : ℝ) * power ^ 2 := by
    have hcast :
        (((rationalDyadicSqrtNumerator
          value precision : ℚ) ^ 2 : ℚ) : ℝ) ≤
          ((value * ((2 : ℚ) ^ precision) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hlowerQ
    simpa only [Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_mul, Rat.cast_ofNat] using hcast
  have hupperR : (value : ℝ) * power ^ 2 <
      ((root + 1 : ℕ) : ℝ) ^ 2 := by
    have hcast :
        ((value * ((2 : ℚ) ^ precision) ^ 2 : ℚ) : ℝ) <
          ((((root + 1 : ℕ) : ℚ) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hupperQ
    simpa only [Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_mul, Rat.cast_ofNat] using hcast
  have hscaledSqrt :
      Real.sqrt ((value : ℝ) * power ^ 2) =
        Real.sqrt (value : ℝ) * power := by
    rw [Real.sqrt_mul hvalueReal,
      Real.sqrt_sq hpower.le]
  have hrootLower :
      (root : ℝ) ≤
        Real.sqrt ((value : ℝ) * power ^ 2) := by
    exact (Real.le_sqrt
      (Nat.cast_nonneg _) (mul_nonneg hvalueReal
        (sq_nonneg power))).2 hlowerR
  have hrootUpper :
      Real.sqrt ((value : ℝ) * power ^ 2) <
        ((root + 1 : ℕ) : ℝ) := by
    exact (Real.sqrt_lt'
      (by positivity : 0 < ((root + 1 : ℕ) : ℝ))).2
        hupperR
  simp only [rationalDyadicSqrtLower,
    Rat.cast_div, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat]
  constructor
  · change (root : ℝ) / power ≤
      Real.sqrt (value : ℝ)
    exact (div_le_iff₀ hpower).2
      (by simpa only [hscaledSqrt] using hrootLower)
  · change Real.sqrt (value : ℝ) <
      (root : ℝ) / power + 1 / power
    have hdiv : Real.sqrt (value : ℝ) <
        ((root + 1 : ℕ) : ℝ) / power :=
      (lt_div_iff₀ hpower).2
        (by simpa only [hscaledSqrt] using hrootUpper)
    simpa only [Nat.cast_add, Nat.cast_one, add_div] using hdiv

end SymPlGH.Core
