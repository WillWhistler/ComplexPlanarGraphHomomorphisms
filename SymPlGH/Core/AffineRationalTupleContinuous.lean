module

public import SymPlGH.Core.AffinePolynomialTopologyNoetherian
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.MoveAdd
/-!
# Rational coordinate maps on a polynomial nonzero locus

A tuple of polynomial numerators divided by one polynomial denominator
is continuous for the point-set polynomial topology where the
denominator is nonzero. The proof clears a finite denominator power
from each target polynomial equation.
-/

@[expose] public section

namespace SymPlGH

variable {ι κ K : Type*} [Field K]

/-- The points where the polynomial `D` does not vanish. -/
def polynomialNonzeroLocus (D : MvPolynomial ι K) : Set (ι → K) :=
  {x | MvPolynomial.eval x D ≠ 0}

/-- The tuple of rational functions `P k / D` on the nonzero locus of `D`. -/
noncomputable def rationalTupleMap
    (P : κ → MvPolynomial ι K) (D : MvPolynomial ι K)
    (x : polynomialNonzeroLocus D) : κ → K :=
  fun k => MvPolynomial.eval x.1 (P k) /
    MvPolynomial.eval x.1 D

end SymPlGH
