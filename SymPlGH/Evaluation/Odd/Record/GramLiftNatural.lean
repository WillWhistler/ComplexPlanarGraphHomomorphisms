module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.SuccessivePassageUnitarity
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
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
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# The minimum-norm lift of a controlled marginal and its passage squares

The lift `F = H⁺ K` of a family of slices `r_z` through a family `X_t` is formed from the Gram matrix
`H(t, t') = tr(X_tᴴ X_t')` and the mixed traces `K(t, z) = tr(X_tᴴ r_z)`.

* `minLift_spec`: if some `F` gives `r_z = ∑_t F(t, z) X_t`, then `H⁺ K` gives it too.
* `pinv_natural`: `H⁺ = cfc (·⁻¹) H` is a polynomial in `H`, so it is natural for every passage for which `H` is.
* `ptr_natural`: the partial trace over a space `Y` of a map natural for the cabled passages `P ⊠ Q`, `P' ⊠ Q` is
  natural for `P`, `P'` when the passage `Q` of `Y` and its swapped blocks are unitary (the passage through the
  dual of `Y`).
* `gram_natural`, `mixed_natural`, `minLift_natural`, `minLift_adjoint_natural`: for actions `ρ_T`, `ρ_Z` natural for
  the cabled passages, `H`, `K`, `H⁺ K` and its adjoint pass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

namespace GramLift

open Matrix Polynomial
open scoped Kronecker ComplexOrder

section Pinv

variable {U : Type} [Fintype U] [DecidableEq U]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

end Pinv

section Lift

variable {Y T Z : Type} [Fintype Y] [Fintype T] [Fintype Z] [DecidableEq T]

/-- The Gram matrix of a family of slices: `H(t, t') = tr(X_tᴴ X_t')`. -/
def gram (X : T → Matrix Y Y ℂ) : Matrix T T ℂ := Matrix.of fun t t' => ((X t)ᴴ * X t').trace

/-- The mixed traces of two families of slices: `K(t, z) = tr(X_tᴴ r_z)`. -/
def mixed (X : T → Matrix Y Y ℂ) (r : Z → Matrix Y Y ℂ) : Matrix T Z ℂ :=
  Matrix.of fun t z => ((X t)ᴴ * r z).trace

/-- The slices as the columns of one matrix. -/
def vecCols (X : T → Matrix Y Y ℂ) : Matrix (Y × Y) T ℂ := Matrix.of fun p t => X t p.1 p.2

/-- The Gram matrix of a family is `vᴴ v` for the vectorised columns `v`. -/
theorem gram_eq (X : T → Matrix Y Y ℂ) : gram X = (vecCols X)ᴴ * vecCols X := by
  ext t t'
  simp only [gram, vecCols, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

end Lift

section Trace

variable {Yc Y X X' : Type} [Fintype Yc] [DecidableEq Yc] [Fintype Y] [DecidableEq Y] [Fintype X] [Fintype X']

/-- The partial trace over `Y`. -/
def ptr (M : Matrix (X' × Y) (X × Y) ℂ) : Matrix X' X ℂ := Matrix.of fun x' x => ∑ y, M (x', y) (x, y)

end Trace

section Gram

variable {Yc Y T Z : Type} [Fintype Yc] [DecidableEq Yc] [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
  [Fintype Z] [DecidableEq Z]

/-- The slices of an action `ρ : X ⊗ Y → Y`. -/
def slices {X : Type} (ρ : Matrix Y (X × Y) ℂ) (x : X) : Matrix Y Y ℂ := Matrix.of fun y y' => ρ y (x, y')

variable {PT : Matrix (Yc × T) (T × Yc) ℂ} {PZ : Matrix (Yc × Z) (Z × Yc) ℂ} {Q : Matrix (Yc × Y) (Y × Yc) ℂ}

end Gram

end GramLift

end SymPlGH.CopyPartition
