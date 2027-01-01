/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TracePositivity.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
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
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.RadiusLiminf
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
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
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.WithTopology

/-! # Positive trace terms for the noncommutative exponential Hessian -/

@[expose] public section

open scoped BigOperators MatrixOrder
open Matrix
noncomputable section

namespace PlanarHom.TracePositivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Products of two PSD matrices have nonnegative trace; the product itself
need not be Hermitian or positive semidefinite. -/
theorem trace_mul_nonneg {A B : Matrix V V ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let S := CFC.sqrt B
  have hS : S.IsHermitian := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hs : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hp := (hA.mul_mul_conjTranspose_same S).trace_nonneg
  rw [hS.eq] at hp
  calc
    0 ≤ (S * A * S).trace := hp
    _ = (A * (S * S)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (A * B).trace := by rw [hs]

/-- The individual cyclic trace terms in the exponential derivative are
nonnegative at a PSD base point and a Hermitian direction. -/
theorem trace_pow_mul_direction_nonneg {B D : Matrix V V ℝ}
    (hB : B.PosSemidef) (hD : D.IsHermitian) (k l : ℕ) :
    0 ≤ (B ^ k * D * B ^ l * D).trace := by
  have hQ : (D * B ^ l * D).PosSemidef := by
    simpa only [hD.eq] using (hB.pow l).conjTranspose_mul_mul_same D
  simpa only [Matrix.mul_assoc] using trace_mul_nonneg (hB.pow k) hQ

omit [DecidableEq V] in
/-- The zeroth cyclic term is strictly positive for a nonzero Hermitian
real direction, including all degenerate dimension cases vacuously. -/
theorem trace_direction_sq_pos {D : Matrix V V ℝ}
    (hD : D.IsHermitian) (hne : D ≠ 0) : 0 < (D * D).trace := by
  have hnonneg : 0 ≤ (D * D).trace := by
    simpa only [hD.eq] using (Matrix.posSemidef_conjTranspose_mul_self D).trace_nonneg
  have hnz : (D * D).trace ≠ 0 := by
    simpa only [hD.eq] using
      (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := D)).not.mpr hne
  exact lt_of_le_of_ne hnonneg (Ne.symm hnz)

/-- Every real Hermitian matrix has a nonnegative scalar identity shift that
is PSD. The explicit shift is the sum of absolute eigenvalues. -/
theorem exists_nonneg_scalar_shift_posSemidef {A : Matrix V V ℝ}
    (hA : A.IsHermitian) : ∃ a : ℝ, 0 ≤ a ∧ (A + a • (1 : Matrix V V ℝ)).PosSemidef := by
  let a : ℝ := ∑ i, |hA.eigenvalues i|
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hshiftEigen (i : V) : 0 ≤ hA.eigenvalues i + a := by
    have hi : |hA.eigenvalues i| ≤ a :=
      Finset.single_le_sum (fun j _ => abs_nonneg (hA.eigenvalues j)) (Finset.mem_univ i)
    have hl := neg_abs_le (hA.eigenvalues i)
    linarith
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have he : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hd : Matrix.diagonal (fun i => hA.eigenvalues i + a) =
      Matrix.diagonal hA.eigenvalues + a • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hs : U * Matrix.diagonal (fun i => hA.eigenvalues i + a) * Uᴴ =
      A + a • (1 : Matrix V V ℝ) := by
    rw [hd, Matrix.mul_add, Matrix.add_mul, ← he, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU]
  refine ⟨a, ha, ?_⟩
  rw [← hs]
  exact (Matrix.posSemidef_diagonal_iff.mpr hshiftEigen).mul_mul_conjTranspose_same U

end PlanarHom.TracePositivity
