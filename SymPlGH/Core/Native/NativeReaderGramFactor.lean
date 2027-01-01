module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.DotProduct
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
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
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
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Coefficients of a reader in its occupying Gram factor
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix ComplexOrder

variable {V A X : Type} [Fintype V] [Fintype A] [Fintype X]
  [DecidableEq V] [DecidableEq A]

/-- Equal row Grams and orthogonal occupied columns of one common
nonzero length give exact coefficient recovery. The coefficient
rows resolve the identity on the occupied columns. -/
theorem gramFactor_orthogonalCoefficients
    (B : Matrix V A ℂ) (F : Matrix V X ℂ) (d : ℝ) (live : d ≠ 0)
    (basis : Bᴴ * B = (d : ℂ) • 1)
    (sameGram : F * Fᴴ = B * Bᴴ) :
    ∃ U : Matrix A X ℂ, F = B * U ∧ U * Uᴴ = 1 := by
  let r : ℂ := d
  let P := B * Bᴴ
  let U := r⁻¹ • (Bᴴ * F)
  have live' : r ≠ 0 := Complex.ofReal_ne_zero.mpr live
  have square : P * P = r • P := by
    calc
      _ = B * (Bᴴ * B) * Bᴴ := by simp only [P,Matrix.mul_assoc]
      _ = _ := by rw [basis,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  have zero : (1 - r⁻¹ • P) * (F * Fᴴ) = 0 := by
    rw [sameGram,show B * Bᴴ = P from rfl,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,
      square,smul_smul,inv_mul_cancel₀ live',one_smul,sub_self]
  have fixed := (Matrix.mul_self_mul_conjTranspose_eq_zero F (1 - r⁻¹ • P)).mp zero
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,Matrix.smul_mul] at fixed
  have reconstruct : F = B * U := by
    rw [show U = r⁻¹ • (Bᴴ * F) from rfl,Matrix.mul_smul,← Matrix.mul_assoc]
    exact fixed
  have gram : (Bᴴ * F) * (Bᴴ * F)ᴴ = r ^ 2 • 1 := by
    calc
      _ = Bᴴ * (F * Fᴴ) * B := by
        simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = (Bᴴ * B) * (Bᴴ * B) := by rw [sameGram]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [basis,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,pow_two]
  have z : r⁻¹ * r⁻¹ * r ^ 2 = 1 := by field_simp
  have unit : U * Uᴴ = 1 := by
    change (r⁻¹ • (Bᴴ * F)) * (r⁻¹ • (Bᴴ * F))ᴴ = _
    rw [Matrix.conjTranspose_smul,star_inv₀,show star r = r from Complex.conj_ofReal d,
      Matrix.smul_mul,Matrix.mul_smul,gram,smul_smul,smul_smul,z,one_smul]
  exact ⟨U,reconstruct,unit⟩

end SymPlGH
