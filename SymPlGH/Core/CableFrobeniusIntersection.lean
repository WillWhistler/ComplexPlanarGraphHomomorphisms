module

public import SymPlGH.Core.SupportedFrobeniusProduct
public import Mathlib.Analysis.Matrix.PosDef
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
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
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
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
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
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
# Frobenius laws from the intersection of two copied ranges

The two copied ranges commute as projections. Their intersection
is the image of either iterated copy when both partial counits
intertwine the opposite projection and the intersection has the
trace of a single copy. A common counit identifies the two maps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical ComplexOrder

variable {X Y Z : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] in
/-- Two orthogonal projections, one absorbing the other with the same trace, are equal. -/
theorem projection_eq_of_absorb_of_trace
    (P Q : Matrix Z Z ℂ)
    (adjP : Pᴴ = P) (adjQ : Qᴴ = Q)
    (squareP : P * P = P) (squareQ : Q * Q = Q)
    (absorb : P * Q = Q) (trace : P.trace = Q.trace) :
    P = Q := by
  have reverse : Q * P = Q := by
    simpa only [Matrix.conjTranspose_mul, adjP, adjQ] using
      congrArg Matrix.conjTranspose absorb
  have zero : Matrix.trace ((P - Q)ᴴ * (P - Q)) = 0 := by
    rw [Matrix.conjTranspose_sub, adjP, adjQ, sub_mul, mul_sub, mul_sub,
      squareP, squareQ, absorb, reverse, sub_self, sub_zero,
      Matrix.trace_sub, trace, sub_self]
  exact sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 zero)

omit [DecidableEq Y] [Fintype Z] [DecidableEq Z] in
private theorem copy_range_adj (A : Matrix Z Y ℂ) : (A * Aᴴ)ᴴ = A * Aᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

omit [DecidableEq Z] in
private theorem copy_range_square (A : Matrix Z Y ℂ) (isometry : Aᴴ * A = 1) :
    (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc A, isometry, Matrix.mul_one]

omit [DecidableEq Z] in
private theorem partialCounit_range
    (D : Matrix Y X ℂ) (A : Matrix Z Y ℂ) (F : Matrix Z Z ℂ)
    (isometryD : Dᴴ * D = 1) (isometryA : Aᴴ * A = 1)
    (commute : F * (A * Aᴴ) = (A * Aᴴ) * F)
    (cap : Matrix Y Z ℂ) (capA : cap * A = 1)
    (across : cap * F = (D * Dᴴ) * cap) :
    (A * D) * (A * D)ᴴ * (F * (A * Aᴴ)) = F * (A * Aᴴ) := by
  let E := A * Aᴴ
  let P := D * Dᴴ
  have capE : cap * E = Aᴴ := by
    change cap * (A * Aᴴ) = Aᴴ
    rw [← Matrix.mul_assoc, capA, Matrix.one_mul]
  have adjE : Aᴴ * E = Aᴴ := by
    change Aᴴ * (A * Aᴴ) = Aᴴ
    rw [← Matrix.mul_assoc, isometryA, Matrix.one_mul]
  have across' : cap * F = P * cap := across
  have read : Aᴴ * (F * E) = P * (cap * E) := by
    rw [commute, ← Matrix.mul_assoc Aᴴ, adjE, ← capE, Matrix.mul_assoc cap,
      ← commute, ← Matrix.mul_assoc cap, across', Matrix.mul_assoc P]
  change (A * D) * (A * D)ᴴ * (F * E) = F * E
  calc
    _ = A * (P * (Aᴴ * (F * E))) := by
      simp only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = A * (P * (P * (cap * E))) := by rw [read]
    _ = A * (P * (cap * E)) := by
      rw [← Matrix.mul_assoc P, copy_range_square D isometryD]
    _ = A * (cap * (F * E)) := by
      rw [← Matrix.mul_assoc cap F E, across', Matrix.mul_assoc P cap E]
    _ = F * E := by
      rw [commute, ← Matrix.mul_assoc cap E F, capE, ← Matrix.mul_assoc A]

omit [DecidableEq Z] in
private theorem intersection_eq_iteratedCopy
    (D : Matrix Y X ℂ) (A : Matrix Z Y ℂ) (F : Matrix Z Z ℂ)
    (isometryD : Dᴴ * D = 1) (isometryA : Aᴴ * A = 1)
    (adjF : Fᴴ = F) (squareF : F * F = F)
    (commute : F * (A * Aᴴ) = (A * Aᴴ) * F)
    (trace : (F * (A * Aᴴ)).trace = (1 : Matrix X X ℂ).trace)
    (cap : Matrix Y Z ℂ) (capA : cap * A = 1)
    (across : cap * F = (D * Dᴴ) * cap) :
    F * (A * Aᴴ) = (A * D) * (A * D)ᴴ := by
  let E := A * Aᴴ
  let M := A * D
  have iso : Mᴴ * M = 1 := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A,
      isometryA, Matrix.one_mul, isometryD]
  have adj : (F * E)ᴴ = F * E := by
    rw [Matrix.conjTranspose_mul, copy_range_adj A, adjF]
    exact commute.symm
  have commute' : E * F = F * E := commute.symm
  have squareE : E * E = E := copy_range_square A isometryA
  have square : (F * E) * (F * E) = F * E := by
    calc
      _ = F * ((E * F) * E) := by simp only [Matrix.mul_assoc]
      _ = (F * F) * (E * E) := by rw [commute']; simp only [Matrix.mul_assoc]
      _ = _ := by rw [squareF, squareE]
  have sameTrace : (F * E).trace = (M * Mᴴ).trace := by
    rw [Matrix.trace_mul_comm M Mᴴ, iso]
    exact trace
  exact (projection_eq_of_absorb_of_trace _ _ (copy_range_adj M) adj
    (copy_range_square M iso) square (partialCounit_range D A F isometryD isometryA commute cap capA across)
    sameTrace.symm).symm

omit [DecidableEq Z] in
/-- The copied range equations and partial counits determine
both coassociativity and the first Frobenius equation. -/
theorem cableFrobenius_of_copyIntersection
    (D : Matrix Y X ℂ) (A B : Matrix Z Y ℂ)
    (isometryD : Dᴴ * D = 1) (isometryA : Aᴴ * A = 1) (isometryB : Bᴴ * B = 1)
    (commute : (A * Aᴴ) * (B * Bᴴ) = (B * Bᴴ) * (A * Aᴴ))
    (trace : ((A * Aᴴ) * (B * Bᴴ)).trace = (1 : Matrix X X ℂ).trace)
    (capA capB : Matrix Y Z ℂ)
    (capA_left : capA * A = 1) (capB_right : capB * B = 1)
    (acrossA : capA * (B * Bᴴ) = (D * Dᴴ) * capA)
    (acrossB : capB * (A * Aᴴ) = (D * Dᴴ) * capB)
    (cap : Matrix X Z ℂ)
    (cap_left : cap * (A * D) = 1) (cap_right : cap * (B * D) = 1) :
    A * D = B * D ∧ Aᴴ * B = D * Dᴴ := by
  let E := A * Aᴴ
  let F := B * Bᴴ
  let L := A * D
  let R := B * D
  have left : E * F = L * Lᴴ := commute.trans
    (intersection_eq_iteratedCopy D A F isometryD isometryA (copy_range_adj B)
      (copy_range_square B isometryB) commute.symm
      (by rw [← commute]; exact trace) capA capA_left acrossA)
  have right : E * F = R * Rᴴ :=
    intersection_eq_iteratedCopy D B E isometryD isometryB (copy_range_adj A)
      (copy_range_square A isometryA) commute trace capB capB_right acrossB
  have read (M : Matrix Z X ℂ) (counit : cap * M = 1) :
      (M * Mᴴ) * capᴴ = M := by
    rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, counit,
      Matrix.conjTranspose_one, Matrix.mul_one]
  have same : L = R := calc
    L = (L * Lᴴ) * capᴴ := (read L cap_left).symm
    _ = (R * Rᴴ) * capᴴ := by rw [← left, right]
    _ = R := read R cap_right
  refine ⟨same, ?_⟩
  have leftRead : Aᴴ * E = Aᴴ := by
    change Aᴴ * (A * Aᴴ) = Aᴴ
    rw [← Matrix.mul_assoc, isometryA, Matrix.one_mul]
  have rightRead : F * B = B := by
    change B * Bᴴ * B = B
    rw [Matrix.mul_assoc, isometryB, Matrix.mul_one]
  calc
    Aᴴ * B = Aᴴ * (E * F) * B := by
      rw [← Matrix.mul_assoc Aᴴ E, leftRead, Matrix.mul_assoc Aᴴ, rightRead]
    _ = Aᴴ * (L * Rᴴ) * B := by rw [left, ← same]
    _ = D * Dᴴ := by
      simp only [L, R, Matrix.conjTranspose_mul]
      rw [← Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Aᴴ, isometryA, Matrix.one_mul,
        Matrix.mul_assoc D, Matrix.mul_assoc Dᴴ, isometryB, Matrix.mul_one]

end SymPlGH.CopyPartition
