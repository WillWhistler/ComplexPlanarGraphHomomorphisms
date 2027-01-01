module

public import SymPlGH.Problem.ParallelValue
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Edge-weight polynomial for planar zero-field Ising

For a fixed plane multigraph, the two-color zero-field Ising value is a
polynomial in its off-diagonal edge weight. Its degree is at most the
number of edge occurrences, including loops and parallel occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators

/-- The symmetric two-color interaction with equal-color weight one. -/
def zeroFieldIsingPresentation
    (field : ExactFieldPresentation) (weight : field.K) :
    Presentation 2 where
  field := field
  interaction := {
    table i j := if i = j then 1 else weight
    symmetric i j := by
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
  }

end SymPlGH.GHStatement
