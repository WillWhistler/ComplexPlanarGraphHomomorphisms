module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.Rank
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
public import Mathlib.Algebra.Order.Monovary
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
# The rank of a Hermitian matrix and its traces

Theorem 13.32 and Section 44, the size in a concrete realization:
`rank G ≥ (Tr G)² / Tr(G²)`, by Cauchy–Schwarz on the nonzero eigenvalues (`sq_trace_le_rank_mul`).
For a Gram matrix `Wᴴ W` the rank is the rank of `W` (`sq_trace_gram_le`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugating by a unitary matrix keeps the trace. -/
theorem trace_unitary_conj (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    trace ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) = trace X := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- **The square of the trace of a Hermitian matrix is at most its rank times the trace of its
square.** -/
theorem sq_trace_le_rank_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (trace A).re ^ 2 ≤ A.rank * (trace (A * A)).re := by
  have htr : (trace A).re = ∑ i, hA.eigenvalues i := by
    rw [hA.trace_eq_sum_eigenvalues]
    simp
  have htr2 : (trace (A * A)).re = ∑ i, hA.eigenvalues i ^ 2 := by
    have hspec := hA.spectral_theorem
    have hAA : A * A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        (diagonal (RCLike.ofReal ∘ hA.eigenvalues) * diagonal (RCLike.ofReal ∘ hA.eigenvalues)) *
          star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
      conv_lhs => rw [hspec]
      rw [← map_mul, Unitary.conjStarAlgAut_apply]
    rw [hAA, trace_unitary_conj, diagonal_mul_diagonal, trace_diagonal]
    simp [sq]
  rw [htr, htr2, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsplit : ∑ i, hA.eigenvalues i = ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0),
      hA.eigenvalues i := by
    rw [Finset.sum_filter_ne_zero]
  rw [hsplit]
  calc _ ≤ ((Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0)).card : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), hA.eigenvalues i ^ 2 :=
          sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg _))
      (Nat.cast_nonneg _)

variable {m : Type*} [Fintype m]

/-- **The Gram inequality**: for the Gram matrix `G = Wᴴ W` of the columns of `W`,
`(Tr G)² ≤ rank W · Tr(G²)`. -/
theorem sq_trace_gram_le (W : Matrix m n ℂ) :
    (trace (Wᴴ * W)).re ^ 2 ≤ W.rank * (trace (Wᴴ * W * (Wᴴ * W))).re := by
  have h := sq_trace_le_rank_mul (isHermitian_conjTranspose_mul_self W)
  rwa [rank_conjTranspose_mul_self] at h

end SymPlGH.Tensor.Symmetry
