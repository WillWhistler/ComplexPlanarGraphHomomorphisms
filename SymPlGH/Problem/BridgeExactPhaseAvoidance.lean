module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Exact phase choices for bridge sampling

Adjoining the imaginary unit gives infinitely many exact unit phases
through rational Cayley parameters. Each real-part vanishing
condition excludes the roots of one nonzero polynomial.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

private def cayley (n : ℕ) : ℂ :=
  (1 + (n : ℂ) * Complex.I) / (1 - (n : ℂ) * Complex.I)

private theorem cayley_denominator_live (n : ℕ) : (1 : ℂ) - (n : ℂ) * Complex.I ≠ 0 := by
  intro zero
  have re := congrArg Complex.re zero
  simp [Complex.mul_re] at re

private theorem cayley_injective : Function.Injective cayley := by
  intro n m eq
  have cross := (div_eq_div_iff (cayley_denominator_live n) (cayley_denominator_live m)).mp eq
  have core : (n : ℂ) * Complex.I = (m : ℂ) * Complex.I := by
    linear_combination cross / 2
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero core

private theorem cayley_normSq (n : ℕ) : Complex.normSq (cayley n) = 1 := by
  unfold cayley
  rw [map_div₀ Complex.normSq]
  have h : Complex.normSq (1 + (n : ℂ) * Complex.I) = Complex.normSq (1 - (n : ℂ) * Complex.I) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  rw [h]
  exact div_self (Complex.normSq_pos.mpr (cayley_denominator_live n)).ne'

private def realPartObstruction (coefficient : ℂ) (degree : ℕ) : Polynomial ℂ :=
  Polynomial.C coefficient * Polynomial.X ^ (2 * degree) + Polynomial.C (star coefficient)

private theorem realPartObstruction_live (coefficient : ℂ) (live : coefficient ≠ 0)
    (degree : ℕ) (positive : 0 < degree) :
    realPartObstruction coefficient degree ≠ 0 := by
  intro zero
  have read := congrArg (fun P : Polynomial ℂ => P.coeff 0) zero
  have h : 0 ≠ 2 * degree := (Nat.mul_pos (by decide) positive).ne
  simp [realPartObstruction, h, live] at read

private theorem realPartObstruction_root (coefficient : ℂ) (degree : ℕ) (u : ℂ)
    (unit : Complex.normSq u = 1) (vanishes : (coefficient * u ^ degree).re = 0) :
    (realPartObstruction coefficient degree).IsRoot u := by
  have equal : star u * u = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, unit, Complex.ofReal_one]
  have root : coefficient * u ^ degree + star (coefficient * u ^ degree) = 0 := by
    rw [Complex.star_def, Complex.add_conj, vanishes, mul_zero, Complex.ofReal_zero]
  have cancel : star (coefficient * u ^ degree) * u ^ degree = star coefficient := by
    rw [star_mul, star_pow]
    calc
      _ = star coefficient * (star u ^ degree * u ^ degree) := by ring
      _ = _ := by rw [← mul_pow, equal, one_pow, mul_one]
  unfold Polynomial.IsRoot realPartObstruction
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, pow_mul, pow_two]
  calc
    _ = (coefficient * u ^ degree + star (coefficient * u ^ degree)) * u ^ degree := by
      rw [add_mul, cancel]
      ring
    _ = 0 := by rw [root, zero_mul]

/-- Find an exact field value of unit modulus avoiding all the given
real-part zero sets. The imaginary unit is an explicit input in that
same field. -/
theorem exists_exactUnitPhase_avoiding_realZeros
    {K I : Type} [Field K] [Finite I] (embed : K →+* ℂ)
    (imaginary : K) (imaginaryRead : embed imaginary = Complex.I)
    (coefficient : I → ℂ) (live : ∀ j, coefficient j ≠ 0)
    (degree : I → ℕ) (positive : ∀ j, 0 < degree j) :
    ∃ phase : K, Complex.normSq (embed phase) = 1 ∧
      ∀ j, (coefficient j * embed phase ^ degree j).re ≠ 0 := by
  let excluded : Set ℂ := ⋃ j : I, {z | (realPartObstruction (coefficient j) (degree j)).IsRoot z}
  have finite : excluded.Finite := Set.finite_iUnion fun j =>
    Polynomial.finite_setOfPred_isRoot (realPartObstruction_live (coefficient j) (live j) (degree j) (positive j))
  obtain ⟨z, ⟨⟨n, rfl⟩, kept⟩⟩ :=
    ((Set.infinite_range_of_injective cayley_injective).sdiff finite).nonempty
  let phase := (1 + (n : K) * imaginary) / (1 - (n : K) * imaginary)
  have equal : embed phase = cayley n := by
    simp [phase, cayley, map_div₀, imaginaryRead]
  refine ⟨phase, equal ▸ ?_, ?_⟩
  · exact cayley_normSq n
  · intro j zero
    rw [equal] at zero
    exact kept (Set.mem_iUnion.mpr ⟨j, realPartObstruction_root (coefficient j) (degree j)
      (cayley n) (cayley_normSq n) zero⟩)

end SymPlGH.TwoSorted
