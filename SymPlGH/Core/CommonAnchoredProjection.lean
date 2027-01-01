module

public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Tactic.IrreducibleDef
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
# The common projection of a product-closed family

A least-rank member of a nonempty family of orthogonal
projections closed under composition has range in the range of
every member. The argument makes no finiteness assumption on
the number of projections.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical ComplexOrder

variable {I : Type*} [Fintype I]

/-- A product-closed nonempty family of orthogonal projections
contains its projection onto the common range. -/
theorem exists_commonProjection_of_productClosed
    (S : Set (Matrix I I ℂ)) (nonempty : S.Nonempty)
    (projection : ∀ P ∈ S, P.IsHermitian ∧ IsIdempotentElem P)
    (products : ∀ P ∈ S, ∀ Q ∈ S, P * Q ∈ S) :
    ∃ P ∈ S, ∀ Q ∈ S, P * Q = P ∧ Q * P = P := by
  have occupied : ∃ r : ℕ, ∃ P ∈ S, P.rank = r := by
    obtain ⟨P,mem⟩ := nonempty
    exact ⟨P.rank,P,mem,rfl⟩
  obtain ⟨P,mem,rank⟩ := Nat.find_spec occupied
  refine ⟨P,mem,fun Q other => ?_⟩
  have productMem := products P mem Q other
  have minRank : P.rank ≤ (P*Q).rank := by
    rw [rank]
    exact Nat.find_min' occupied ⟨P*Q,productMem,rfl⟩
  have rankEq := le_antisymm (Matrix.rank_mul_le_left P Q) minRank
  obtain ⟨pHerm,pIdem⟩ := projection P mem
  obtain ⟨qHerm,_⟩ := projection Q other
  obtain ⟨prodHerm,prodIdem⟩ := projection (P*Q) productMem
  have commute : Q * P = P * Q := by
    calc
      _ = (P * Q)ᴴ := by rw [Matrix.conjTranspose_mul,show Pᴴ = P from pHerm,show Qᴴ = Q from qHerm]
      _ = P*Q := prodHerm
  have contain : P * (P*Q) = P*Q := by rw [← Matrix.mul_assoc,pIdem.eq]
  have contain' : (P*Q) * P = P*Q := by
    calc
      _ = P * (Q*P) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [commute,contain]
  have complement : (P - P*Q) * (P - P*Q) = P - P*Q := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,pIdem.eq,contain,contain',prodIdem.eq,sub_self,sub_zero]
  have trace : (P - P*Q).trace = 0 := by
    rw [Matrix.trace_sub,Core.matrixIdempotent_trace_eq_rank _ pIdem.eq,
      Core.matrixIdempotent_trace_eq_rank _ prodIdem.eq,rankEq,sub_self]
  have psd : (P - P*Q).PosSemidef := by
    have square : (P - P*Q)ᴴ * (P - P*Q) = P - P*Q := by
      rw [Matrix.conjTranspose_sub,show Pᴴ = P from pHerm,show (P*Q)ᴴ = P*Q from prodHerm,complement]
    exact square ▸ Matrix.posSemidef_conjTranspose_mul_self _
  have equal := (sub_eq_zero.mp (psd.trace_eq_zero_iff.mp trace)).symm
  exact ⟨equal,commute.trans equal⟩

end SymPlGH
