module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Partial isometries and commuting channel projections

An idempotent adjoint product makes its map a partial isometry.
Two orthogonal projections commute whenever their return through
one another is again a projection.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix ComplexOrder

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- A map with an idempotent adjoint product is unchanged by
precomposition with that product. -/
theorem mul_adjointProduct_eq_of_idempotent
    (T : Matrix J I ℂ) (h : IsIdempotentElem (Tᴴ * T)) :
    T * (Tᴴ * T) = T := by
  let A := Tᴴ * T
  have zero : A * (1 - A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, show A * A = A from h, sub_self]
  have hT := (Matrix.conjTranspose_mul_self_mul_eq_zero T (1 - A)).mp zero
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hT
  exact hT.symm

/-- The final projection acts as identity on the map's image. -/
theorem finalProjection_mul_eq_of_initial
    (T : Matrix J I ℂ) (h : IsIdempotentElem (Tᴴ * T)) :
    (T * Tᴴ) * T = T := by
  rw [Matrix.mul_assoc, mul_adjointProduct_eq_of_idempotent T h]

/-- Idempotence of the initial projection gives idempotence of the
final projection at the other sort. -/
theorem finalProjection_idempotent_of_initial
    (T : Matrix J I ℂ) (h : IsIdempotentElem (Tᴴ * T)) :
    IsIdempotentElem (T * Tᴴ) := by
  change (T * Tᴴ) * (T * Tᴴ) = T * Tᴴ
  calc
    _ = (T * (Tᴴ * T)) * Tᴴ := by simp only [Matrix.mul_assoc]
    _ = T * Tᴴ := by rw [mul_adjointProduct_eq_of_idempotent T h]

/-- If the compressed return of two orthogonal projections is
idempotent, the two projections commute. -/
theorem commute_of_idempotentSandwich
    (E F : Matrix I I ℂ) (eh : E.IsHermitian) (fh : F.IsHermitian)
    (ei : IsIdempotentElem E) (fi : IsIdempotentElem F)
    (sandwich : IsIdempotentElem (F * E * F)) :
    Commute E F := by
  let X := (1 - F) * E * F
  have adjoint : Xᴴ = F * E * (1 - F) := by
    have he : Eᴴ = E := eh
    have hf : Fᴴ = F := fh
    simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      he, hf, Matrix.mul_assoc]
  have complement : (1 - F) * (1 - F) = 1 - F := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, fi.eq, sub_self, sub_zero]
  have zero : Xᴴ * X = 0 := by
    rw [adjoint]
    change (F * E * (1 - F)) * ((1 - F) * E * F) = 0
    calc
      _ = F * E * ((1 - F) * (1 - F)) * E * F := by simp only [Matrix.mul_assoc]
      _ = F * E * (1 - F) * E * F := by rw [complement]
      _ = F * (E * E) * F - F * E * F * E * F := by noncomm_ring
      _ = F * E * F - (F * E * F) * (F * E * F) := by
        rw [ei.eq]
        have h : (F * E * F) * (F * E * F) = F * E * F * E * F := by
          calc
            _ = F * E * (F * F) * E * F := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [fi.eq]
        rw [h]
      _ = 0 := by rw [sandwich.eq, sub_self]
  have z := Matrix.conjTranspose_mul_self_eq_zero.mp zero
  change (1 - F) * E * F = 0 at z
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at z
  have transposed := congrArg Matrix.conjTranspose z
  have he : Eᴴ = E := eh
  have hf : Fᴴ = F := fh
  simp only [Matrix.conjTranspose_mul, he, hf, ← Matrix.mul_assoc] at transposed
  exact z.trans transposed.symm

end SymPlGH
