module

public import SymPlGH.Core.Native.NativeOccupiedEvaluationMate
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Matrix.Order
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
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
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# The paired occupied spans on the original two coordinates
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open scoped Matrix ComplexOrder

variable {C A M : Type} [Fintype C] [Fintype M]
  [DecidableEq A] [DecidableEq M]

private theorem isometry_overlap_recovers {X : Type} [Fintype X]
    (J : Matrix X A ℂ) (K : Matrix X M ℂ)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (overlapIso : (Kᴴ * J)ᴴ * (Kᴴ * J) = 1) :
    K * (Kᴴ * J) = J := by
  let T := Kᴴ * J
  let V := K * T
  change Tᴴ * T = 1 at overlapIso
  have iso : Vᴴ * V = 1 := by
    simp only [V,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul,overlapIso]
  have read : Vᴴ * J = 1 := by
    rw [show V = K * T from rfl,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    exact overlapIso
  have back : Jᴴ * V = 1 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose read
  have zero : (V-J)ᴴ * (V-J) = 0 := by
    simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,iso,read,back,jIso,sub_self]
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp zero)

/-- If the bilinear trace read is isometric, conjugating the
selected inverse basis recovers the original basis with its
two physical matrix rails reversed. -/
theorem trace_chart_span
    (J : Matrix (C × C) A ℂ) (K : Matrix (C × C) M ℂ)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (pairing : (K.transpose * J.submatrix Prod.swap id)ᴴ *
      (K.transpose * J.submatrix Prod.swap id) = 1) :
    K.map (starRingEnd ℂ) * (K.transpose * J.submatrix Prod.swap id) =
      J.submatrix Prod.swap id := by
  let G := starRingEnd ℂ
  have turnedIso : (J.submatrix Prod.swap id)ᴴ * J.submatrix Prod.swap id = 1 := by
    ext a b
    change (∑ p : C × C, star (J p.swap a) * J p.swap b) = (1 : Matrix A A ℂ) a b
    exact ((Equiv.prodComm C C).sum_comp (fun p => star (J p a) * J p b)).trans
      (congrArg (fun T : Matrix A A ℂ => T a b) jIso)
  have conjugateIso : (K.map G)ᴴ * K.map G = 1 := by
    rw [← Matrix.conjTranspose_map G (fun _ => rfl),← Matrix.map_mul,kIso]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have gram : (K.map G)ᴴ = K.transpose := by
    ext p a
    simp only [Matrix.conjTranspose_apply,Matrix.map_apply,G,starRingEnd_apply,star_star,
      Matrix.transpose_apply]
  rw [← gram]
  apply isometry_overlap_recovers _ _ turnedIso conjugateIso
  rwa [gram]

end SymPlGH.NativeOwner
