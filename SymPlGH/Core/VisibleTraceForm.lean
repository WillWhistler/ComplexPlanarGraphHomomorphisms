module

public import SymPlGH.Core.Matrix.MatrixTraceRadical
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Trace
public import SymPlGH.Core.Finite.FinitePowerSums
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.Algebra.Bilinear
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The trace form on a visible matrix quotient

The matrix trace descends as a field-linear functional to the quotient by
its trace radical. Multiplication followed by that functional is a symmetric,
nondegenerate bilinear form. Finite-dimensionality gives a canonical linear
equivalence with the dual space. This applies to any field; the
characteristic-zero hypothesis enters only in the Jacobson comparison.
-/

@[expose] public section

namespace SymPlGH

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace on a visible matrix quotient, as a linear map over the
coefficient field. -/
noncomputable def matrixVisibleTraceLinear
    {F : Type*} [Field F]
    (S : Subalgebra F (Matrix ι ι F)) :
    MatrixVisibleQuotient S →ₗ[F] F :=
  { (matrixSubalgebraTrace S).quotientTrace.toAddMonoidHom with
    map_smul' := by
      intro c q
      induction q using Quotient.inductionOn' with
      | _ x =>
        change Matrix.trace (c • x.1) = c • Matrix.trace x.1
        exact Matrix.trace_smul c x.1 }

/-- The visible trace of a class is the trace. -/
@[simp]
theorem matrixVisibleTraceLinear_coe
    {F : Type*} [Field F]
    (S : Subalgebra F (Matrix ι ι F)) (x : S) :
    matrixVisibleTraceLinear S (x : MatrixVisibleQuotient S) =
      Matrix.trace x.1 := rfl

/-- The pairing of two visible classes by the trace of their product. -/
noncomputable def matrixVisibleTraceForm
    {F : Type*} [Field F]
    (S : Subalgebra F (Matrix ι ι F)) :
    LinearMap.BilinForm F (MatrixVisibleQuotient S) :=
  (LinearMap.mul F (MatrixVisibleQuotient S)).compr₂
    (matrixVisibleTraceLinear S)

/-- The visible trace form is the quotient trace of the product. -/
@[simp]
theorem matrixVisibleTraceForm_apply
    {F : Type*} [Field F]
    (S : Subalgebra F (Matrix ι ι F))
    (x y : MatrixVisibleQuotient S) :
    matrixVisibleTraceForm S x y =
      (matrixSubalgebraTrace S).quotientTrace.toAddMonoidHom (x * y) := rfl

/-- The visible trace form of classes is the trace of the product. -/
@[simp]
theorem matrixVisibleTraceForm_coe
    {F : Type*} [Field F]
    (S : Subalgebra F (Matrix ι ι F)) (x y : S) :
    matrixVisibleTraceForm S
      (x : MatrixVisibleQuotient S) (y : MatrixVisibleQuotient S) =
      Matrix.trace (x.1 * y.1) := rfl

end SymPlGH
