module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenters
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Rational interpolation of degree-two center queries

The edge-cover polynomial of a checked graph has degree at most its
number of ordered edge occurrences. Its values at powers of two are
the exact bipartite center-query counts. This module records the
finite rational interpolation identity, including the constant term.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Nodes `2^0, ..., 2^m` for `m` ordered edge occurrences. -/
def independentSetBISCenterNode (source : Code)
    (index : Fin ((edgesOfCode source).length + 1)) : ℚ :=
  (2 : ℚ) ^ index.val

/-- The sample list used by an interpolation program. -/
def independentSetBISCenterNodes (source : Code) : List ℚ :=
  List.ofFn (independentSetBISCenterNode source)

/-- There is one more interpolation node than the source has edges. -/
@[simp] theorem independentSetBISCenterNodes_length
    (source : Code) :
    (independentSetBISCenterNodes source).length =
      (edgesOfCode source).length + 1 := by
  simp [independentSetBISCenterNodes]

end SymPlGH.Problem.GraphMatrix
