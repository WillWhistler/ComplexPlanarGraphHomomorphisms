module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.NoncommRing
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
# Equality in the square norm bound for a contraction

The loss in squared Hilbert–Schmidt norm is the trace of a
positive matrix. If this loss vanishes, the initial Gram acts as
identity on the range. The two Gram matrices then agree and are
projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem squareGram_difference (M : Matrix X X ℂ) :
    Mᴴ * (1 - Mᴴ * M) * M = Mᴴ * M - (M * M)ᴴ * (M * M) := by
  simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Squaring a contraction cannot increase its squared
Hilbert–Schmidt norm. -/
theorem squareGram_trace_le (M : Matrix X X ℂ) (contractive : (1 - Mᴴ * M).PosSemidef) :
    ((M * M)ᴴ * (M * M)).trace ≤ (Mᴴ * M).trace := by
  have loss := (contractive.conjTranspose_mul_mul_same M).trace_nonneg
  rw [squareGram_difference,Matrix.trace_sub,sub_nonneg] at loss
  exact loss

/-- Equality in the square norm bound makes the two Gram
matrices equal and idempotent. -/
theorem sameGram_projection_of_squareTrace (M : Matrix X X ℂ)
    (contractive : (1 - Mᴴ * M).PosSemidef)
    (saturated : ((M * M)ᴴ * (M * M)).trace = (Mᴴ * M).trace) :
    Mᴴ * M = M * Mᴴ ∧ IsIdempotentElem (Mᴴ * M) := by
  let H := Mᴴ * M
  let P := M * Mᴴ
  have hHerm : Hᴴ = H := by simp only [H,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have pHerm : Pᴴ = P := by simp only [P,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have traceZero : (Mᴴ * (1 - H) * M).trace = 0 := by
    change (Mᴴ * (1 - Mᴴ * M) * M).trace = 0
    rw [squareGram_difference,Matrix.trace_sub,saturated,sub_self]
  have zero := (contractive.conjTranspose_mul_mul_same M).trace_eq_zero_iff.mp traceZero
  have range : (1 - H) * M = 0 := by
    ext a b
    have atDiag := congrArg (fun A : Matrix X X ℂ => A b b) zero
    let column (x : X) := M x b
    have quad : star column ⬝ᵥ (1 - H) *ᵥ column = 0 := by
      change star column ⬝ᵥ (1 - Mᴴ * M) *ᵥ column = 0
      rw [Matrix.mul_assoc] at atDiag
      simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.zero_apply,Matrix.mulVec,dotProduct,
        Pi.star_apply,column] using atDiag
    exact congrFun (contractive.dotProduct_mulVec_zero_iff.mp quad) a
  have fixed : H * M = M := by
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at range
    exact range.symm
  have hp : H * P = P := by
    change H * (M * Mᴴ) = M * Mᴴ
    rw [← Matrix.mul_assoc,fixed]
  have ph : P * H = P := by
    have mate := congrArg Matrix.conjTranspose hp
    simpa only [Matrix.conjTranspose_mul,hHerm,pHerm] using mate
  have gap : H - P = (1 - P) * H * (1 - P)ᴴ + M * (1 - H) * Mᴴ := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,pHerm,
      Matrix.sub_mul,Matrix.one_mul,ph, Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hp]
    have gram : M * (1 - H) * Mᴴ = P - P * P := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
      simp only [H,P,Matrix.mul_assoc]
    rw [gram,sub_add_cancel]
  have hPSD : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have gapPSD : (H - P).PosSemidef := by
    rw [gap]
    exact (hPSD.mul_mul_conjTranspose_same (1-P)).add (contractive.mul_mul_conjTranspose_same M)
  have gapTrace : (H - P).trace = 0 := by
    rw [Matrix.trace_sub,show H.trace = P.trace from Matrix.trace_mul_comm Mᴴ M,sub_self]
  have same := sub_eq_zero.mp (gapPSD.trace_eq_zero_iff.mp gapTrace)
  refine ⟨same,?_⟩
  change H * H = H
  calc
    H * H = H * P := congrArg (H * ·) same
    _ = P := hp
    _ = H := same.symm

end SymPlGH.CopyPartition
