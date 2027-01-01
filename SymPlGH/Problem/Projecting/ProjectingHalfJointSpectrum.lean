module

public import SymPlGH.Problem.Projecting.ProjectingHalfJointPrep
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Spectrum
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
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Joint eigenspaces of the projecting-half slices

The real and imaginary parts of the regular slices form a commuting
Hermitian family. Their associated operators therefore have joint
eigenspaces spanning the colour space.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- The Hermitian matrix family acting on the standard colour space. -/
noncomputable def ProjectingHalf.hermitianLin
    (P : ProjectingHalf q) (index : Fin q ⊕ Fin q) :
    EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin q) :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
    (P.hermitianFamily index)

/-- Every Hermitian family operator of a projecting half is symmetric. -/
theorem ProjectingHalf.hermitianLin_isSymmetric
    (P : ProjectingHalf q) (index : Fin q ⊕ Fin q) :
    (P.hermitianLin index).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint,
    LinearMap.isSelfAdjoint_iff']
  unfold ProjectingHalf.hermitianLin
  have h := Matrix.toLin_conjTranspose
    (EuclideanSpace.basisFun (Fin q) ℂ)
    (EuclideanSpace.basisFun (Fin q) ℂ)
    (P.hermitianFamily index)
  rw [P.hermitianFamily_isHermitian index] at h
  exact h.symm

/-- The Hermitian parts of the slice operators commute. -/
theorem ProjectingHalf.hermitianLin_commute
    (P : ProjectingHalf q) (first second : Fin q ⊕ Fin q) :
    Commute (P.hermitianLin first) (P.hermitianLin second) := by
  have h := congrArg
    (Matrix.toLin (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin q) ℂ).toBasis)
    (P.hermitianFamily_commute first second).eq
  change (P.hermitianLin first).comp
      (P.hermitianLin second) =
    (P.hermitianLin second).comp
      (P.hermitianLin first)
  unfold ProjectingHalf.hermitianLin
  rw [← Matrix.toLin_mul, ← Matrix.toLin_mul]
  exact h

/-- The joint eigenspaces of the Hermitian real and imaginary parts
span the full colour space. -/
theorem ProjectingHalf.jointEigenspaces_span
    (P : ProjectingHalf q) :
    (⨆ χ : (Fin q ⊕ Fin q) → ℂ,
      ⨅ index,
        Module.End.eigenspace (P.hermitianLin index) (χ index)) = ⊤ := by
  apply LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
  · exact P.hermitianLin_isSymmetric
  · intro first second hne
    exact P.hermitianLin_commute first second

end SymPlGH.ProjectingSpider
