module

public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Exact GH presentation of a finite real field

A supplied rational basis of a real number field gives the same exact
answer coordinates in the public GH problem and the mixed-code source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- Present a finite real field using its supplied rational basis.
The algebraic-closure embedding is chosen independently of the real
inclusion; statements about positive square roots use the latter. -/
def realFieldPresentation
    (F : IntermediateField ℚ ℝ) {d : ℕ}
    (basis : Module.Basis (Fin d) ℚ F) : ExactFieldPresentation := by
  letI : FiniteDimensional ℚ F := Module.Finite.of_basis basis
  letI : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  exact {
    K := F
    dimension := d
    coordinates := basis.equivFun
    intoQbar := (IsAlgClosed.lift (R := ℚ) (S := F)
      (M := Qbar)).toRingHom
  }

/-- The planar homomorphism basis of a real field presentation is the given basis. -/
@[simp] theorem realFieldPresentation_planarHomBasis
    (F : IntermediateField ℚ ℝ) {d : ℕ}
    (basis : Module.Basis (Fin d) ℚ F) :
    (realFieldPresentation F basis).planarHomBasis = basis :=
  Module.Basis.ofEquivFun_equivFun basis

end SymPlGH.GHStatement
