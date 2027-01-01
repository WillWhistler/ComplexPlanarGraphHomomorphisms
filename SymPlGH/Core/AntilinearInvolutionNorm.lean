module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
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
# An antilinear involution at equality in the norm bound

An antilinear map that squares to a Hermitian projection
and has squared Hilbert–Schmidt norm equal to its rank has
a symmetric coordinate matrix. The difference between
the matrix and its transpose measures the excess norm.
-/

@[expose] public section

namespace SymPlGH.CopyPartition

open Matrix
open scoped ComplexOrder

variable {X : Type*} [Fintype X]

/-- Equality of the norm with the projection trace makes the
coordinate matrix of a supported antilinear involution symmetric. -/
theorem antilinearInvolution_matrix_symmetric (D P : Matrix X X ℂ)
    (adjP : Pᴴ = P) (involutive : D * D.map star = P)
    (normSq : (Dᴴ * D).trace = P.trace) :
    D = Dᵀ := by
  have reverse : D.map star * D = P.map star := by
    have lifted := congrArg (fun A : Matrix X X ℂ => A.map (starRingEnd ℂ)) involutive
    have twice : (D.map star).map (starRingEnd ℂ) = D := by
      ext i j
      exact star_star (D i j)
    rw [Matrix.map_mul, twice] at lifted
    exact lifted
  have adjMap : (D.map star)ᴴ = Dᵀ := by
    calc
      _ = (Dᵀ)ᴴᴴ := congrArg Matrix.conjTranspose (Matrix.transpose_conjTranspose D).symm
      _ = _ := Matrix.conjTranspose_conjTranspose _
  have pTranspose : P.map star = Pᵀ := by
    rw [← Matrix.conjTranspose_transpose, adjP]
  have cross₁ : Dᴴ * Dᵀ = P.map star := by
    have adjPT : (P.map star)ᴴ = P.map star := by
      exact (congrArg Matrix.conjTranspose pTranspose).trans (Matrix.transpose_conjTranspose P)
    simpa only [Matrix.conjTranspose_mul, adjMap, adjPT] using
      congrArg Matrix.conjTranspose reverse
  have cross₂ : (Dᵀ)ᴴ * D = P.map star := by
    rw [Matrix.transpose_conjTranspose]
    exact reverse
  have transposeNorm : ((Dᵀ)ᴴ * Dᵀ).trace = P.trace := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      Matrix.trace_transpose, Matrix.trace_mul_comm, normSq]
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    cross₁, cross₂, pTranspose, Matrix.trace_transpose, normSq, transposeNorm, sub_self]

/-- The symmetric coordinate matrix has range Gram operator
equal to its support projection. -/
theorem antilinearInvolution_matrix_gram (D P : Matrix X X ℂ)
    (adjP : Pᴴ = P) (involutive : D * D.map star = P)
    (normSq : (Dᴴ * D).trace = P.trace) :
    D * Dᴴ = P := by
  have symm := antilinearInvolution_matrix_symmetric D P adjP involutive normSq
  have adj : Dᴴ = D.map star := by
    exact (congrArg Matrix.conjTranspose symm).trans (Matrix.transpose_conjTranspose D)
  rw [adj]
  exact involutive

end SymPlGH.CopyPartition
