module

public import SymPlGH.Core.Matrix.MatrixUnitPolynomialTopology
public import SymPlGH.Core.Matrix.MatrixPolynomialUnitLocus
public import Mathlib
public import SymPlGH.Core.RelativeClosedFinitePartition
public import SymPlGH.Core.AffinePolynomialTopologyNoetherian
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Data.Set.Finite.Lemmas
public import SymPlGH.Core.AffineRationalTupleContinuous
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.Separable
public import Mathlib.Data.Finite.Perm
public import Mathlib.Algebra.Algebra.Rat
public import SymPlGH.Core.BoundedDegreeRootsOfUnity
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Data.Finite.Vector
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SymPlGH.Core.Matrix.MatrixTraceRadical
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Trace
public import SymPlGH.Core.Finite.FinitePowerSums
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.KrullDimension
public import SymPlGH.Core.NoetherianFiniteConnectedComponents
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import SymPlGH.Core.Matrix.MatrixRationalRepresentationContinuous
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
/-!
# The exact linear-quotient model needed for E4

The remaining algebraic-group theorem can be supplied as a rational
matrix representation of the ambient closed matrix group whose
kernel is exactly the chosen closed normal subgroup. Kernel equality
implies normality; the representation descends to a faithful model of
the quotient. Rational formulas for its entries imply continuity.

No existence claim for such a model is made here. A construction for
all polynomially closed normal matrix subgroups would close the
remaining E4 quotient-model gap over the original number field.
-/

@[expose] public section

namespace SymPlGH

variable {K X : Type*} [Field K] [Fintype X] [DecidableEq X]

/-- A faithful rational matrix model of `G ⧸ N`, expressed without
introducing the quotient in the data: a rational representation of
`G` with kernel exactly `N`. -/
structure MatrixRationalKernelModel
    (G : Subgroup (Matrix X X K)ˣ) (N : Subgroup G) where
  dimension : ℕ
  representation : G →* (Matrix (Fin dimension) (Fin dimension) K)ˣ
  kernel_eq : representation.ker = N
  numerator : Fin dimension × Fin dimension →
    MvPolynomial (X × X) K
  denominator : MvPolynomial (X × X) K
  denominator_ne_zero : ∀ g : G,
    MvPolynomial.eval
      (matrixCoordinates (g.1 : Matrix X X K))
      denominator ≠ 0
  coordinates : ∀ g : G,
    matrixCoordinates
      (representation g : Matrix (Fin dimension) (Fin dimension) K) =
    rationalTupleMap numerator denominator
      (matrixSubgroupToPolynomialNonzeroLocus
        G denominator denominator_ne_zero g)

namespace MatrixRationalKernelModel

variable {G : Subgroup (Matrix X X K)ˣ} {N : Subgroup G}
  (model : MatrixRationalKernelModel G N)

include model

/-- The kernel subgroup is normal. -/
theorem normal : N.Normal := by
  rw [← model.kernel_eq]
  infer_instance

end MatrixRationalKernelModel

section NumberField

variable [CharZero K] [FiniteDimensional ℚ K]

end NumberField

end SymPlGH
