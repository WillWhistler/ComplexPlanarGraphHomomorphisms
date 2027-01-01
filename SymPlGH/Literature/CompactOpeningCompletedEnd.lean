module

public import SymPlGH.Literature.CompactOpeningMorphismCompletion
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.RadiusLiminf
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# The endomorphism C⋆-algebras of the completion

At each object the completed Hom norm and dagger give a unital
C⋆-algebra. Algebraic commutativity passes to the completion, so the
completed unit can be read on its Gelfand spectrum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger.CStarNorm

open CategoryTheory UniformSpace Completion

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d)

/-- Endomorphisms at the specified object of the completed category. -/
abbrev CompletedEnd (X : C) := End (N.toCompleted.obj X)

def endHomEquiv (X : C) : N.CompletedEnd X ≃ Completion (N.AlgebraicHom X X) :=
  End.homEquiv (X := N.toCompleted.obj X)

@[instance_reducible]
def endNormedRing (X : C) : NormedRing (N.CompletedEnd X) where
  toRing := inferInstance
  toMetricSpace := MetricSpace.induced (N.endHomEquiv X) (N.endHomEquiv X).injective inferInstance
  norm f := ‖N.endHomEquiv X f‖
  dist_eq f g := by
    change dist (N.endHomEquiv X f) (N.endHomEquiv X g) = ‖- N.endHomEquiv X f + N.endHomEquiv X g‖
    exact NormedAddCommGroup.dist_eq _ _
  norm_mul_le f g := by
    let a : Completion (N.AlgebraicHom X X) := f.asHom
    let b : Completion (N.AlgebraicHom X X) := g.asHom
    change ‖N.completedComp b a‖ ≤ ‖a‖ * ‖b‖
    exact (N.norm_completedComp_le b a).trans_eq (mul_comm _ _)

@[instance_reducible]
def endStarRing (X : C) : StarRing (N.CompletedEnd X) where
  star f := End.of (N.dagger.adjoint f.asHom)
  star_involutive f := by
    apply End.ext
    exact N.dagger.adjoint_adjoint f.asHom
  star_mul f g := by
    apply End.ext
    exact N.dagger.adjoint_comp g.asHom f.asHom
  star_add f g := by
    apply End.ext
    exact map_add (N.dagger.adjoint (X := N.toCompleted.obj X) (Y := N.toCompleted.obj X)) f.asHom g.asHom

/-- The completed endomorphism ring with the original identity and adjoint. -/
@[instance_reducible]
def completedEndCStarAlgebra (X : C) : CStarAlgebra (N.CompletedEnd X) :=
  letI := N.endNormedRing X
  letI := N.endStarRing X
  { toNormedRing := N.endNormedRing X
    toStarRing := N.endStarRing X
    toCompleteSpace := by
      have h : Isometry (N.endHomEquiv X) := Isometry.of_dist_eq (fun _ _ => rfl)
      exact (h.isUniformInducing.completeSpace_congr (N.endHomEquiv X).surjective).mpr inferInstance
    norm_mul_self_le := fun f => by
      let a : Completion (N.AlgebraicHom X X) := f.asHom
      change ‖a‖ * ‖a‖ ≤ ‖N.completedComp a (N.completedAdjoint a)‖
      rw [N.completed_cstar, pow_two]
    toNormedAlgebra :=
      { toAlgebra := inferInstanceAs (Algebra ℂ (N.CompletedEnd X))
        norm_smul_le := fun r f => by
          let a : Completion (N.AlgebraicHom X X) := f.asHom
          change ‖r • a‖ ≤ ‖r‖ * ‖a‖
          exact norm_smul_le r a }
    star_smul := fun r f => by
      apply End.ext
      exact map_smulₛₗ (N.dagger.adjoint (X := N.toCompleted.obj X) (Y := N.toCompleted.obj X)) r f.asHom }

theorem completedComp_comm {X : C} (comm : ∀ f g : X ⟶ X, f ≫ g = g ≫ f)
    (f g : Completion (N.AlgebraicHom X X)) : N.completedComp f g = N.completedComp g f := by
  induction f, g using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih f g =>
    change X ⟶ X at f
    change X ⟶ X at g
    change N.completedComp (N.embed f) (N.embed g) = N.completedComp (N.embed g) (N.embed f)
    rw [completedComp_embed, completedComp_embed, comm]

/-- Commutativity of an algebraic endomorphism ring survives completion. -/
@[instance_reducible]
def completedEndCommCStarAlgebra (X : C) (comm : ∀ f g : X ⟶ X, f ≫ g = g ≫ f) :
    CommCStarAlgebra (N.CompletedEnd X) where
  toCStarAlgebra := N.completedEndCStarAlgebra X
  mul_comm f g := by
    apply End.ext
    exact N.completedComp_comm comm g.asHom f.asHom

end SymPlGH.ComplexDagger.CStarNorm
