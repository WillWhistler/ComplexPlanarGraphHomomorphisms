module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
# Exterior trace in a supported chart

The ordinary partial trace contracts the traced factor of a
product sandwich. The retained factor keeps its original maps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix Classical Kronecker

variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype B]

/-- Trace the exterior second factor while retaining the two
indices of the first factor. -/
def traceSecondFactor (T : Matrix (I×J) (I×J) ℂ) : Matrix I I ℂ :=
  Matrix.of fun x y => ∑ z : J, T (x,z) (y,z)

private def traceSecondFactorLinear {U W : Type*} [Fintype W] :
    Matrix (U × W) (U × W) ℂ →ₗ[ℂ] Matrix U U ℂ where
  toFun := traceSecondFactor
  map_add' M N := by
    ext i j
    simp only [traceSecondFactor, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' t M := by
    ext i j
    simp only [traceSecondFactor, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]

private theorem traceSecondFactor_kronecker {U W : Type*} [Fintype W]
    (M : Matrix U U ℂ) (N : Matrix W W ℂ) :
    traceSecondFactor (M ⊗ₖ N) = N.trace • M := by
  ext i j
  change (∑ z : W, M i j * N z z) = (∑ z : W, N z z) * M i j
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The traced legs of a rectangular product sandwich contract to
their return product. No positivity is needed for the ordinary trace. -/
theorem traceSecondFactor_kronecker_sandwich [DecidableEq I]
    (K : Matrix A I ℂ) (L : Matrix I A ℂ) (P : Matrix B J ℂ) (Q : Matrix J B ℂ)
    (T : Matrix (I × J) (I × J) ℂ) :
    traceSecondFactor ((K ⊗ₖ P) * T * (L ⊗ₖ Q)) =
      K * traceSecondFactor (((1 : Matrix I I ℂ) ⊗ₖ (Q * P)) * T) * L := by
  classical
  let blocks (i k : I) := T.submatrix (Prod.mk i) (Prod.mk k)
  have decompose : T = ∑ i : I, ∑ k : I, Matrix.single i k (1 : ℂ) ⊗ₖ blocks i k := by
    ext ⟨x, y⟩ ⟨z, w⟩
    simp only [blocks, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply,
      Matrix.submatrix_apply, ite_mul, one_mul, zero_mul, ite_and]
    simp
  change traceSecondFactorLinear ((K ⊗ₖ P) * T * (L ⊗ₖ Q)) =
    K * traceSecondFactorLinear (((1 : Matrix I I ℂ) ⊗ₖ (Q * P)) * T) * L
  rw [decompose]
  simp only [Matrix.mul_sum, Matrix.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  change traceSecondFactor ((K * Matrix.single i k 1 * L) ⊗ₖ (P * blocks i k * Q)) =
    K * traceSecondFactor ((Matrix.single i k 1) ⊗ₖ ((Q * P) * blocks i k)) * L
  rw [traceSecondFactor_kronecker, traceSecondFactor_kronecker,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_mul_comm (P * blocks i k) Q, Matrix.mul_assoc Q]

/-- The partial trace through a product chart contracts the traced
chart to its identity and leaves both host charts unchanged. -/
theorem traceSecondFactor_supported [DecidableEq J] (K : Matrix A I ℂ) (J₀ : Matrix B J ℂ)
    (supported : J₀ᴴ * J₀ = 1) (T : Matrix (I × J) (I × J) ℂ) :
    traceSecondFactor ((K ⊗ₖ J₀) * T * (K ⊗ₖ J₀)ᴴ) =
      K * traceSecondFactor T * Kᴴ := by
  rw [Matrix.conjTranspose_kronecker, traceSecondFactor_kronecker_sandwich, supported,
    Matrix.one_kronecker_one, Matrix.one_mul]

end SymPlGH
