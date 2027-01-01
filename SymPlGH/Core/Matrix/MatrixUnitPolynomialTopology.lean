module

public import SymPlGH.Core.AffinePolynomialTopologyNoetherian
public import SymPlGH.Core.Matrix.MatrixPolynomialUnitLocus
public import SymPlGH.Core.NoetherianFiniteConnectedComponents
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.DSimpPercent
/-!
# The relative polynomial topology on matrix units

Matrix units inherit the affine polynomial topology through their
matrix entries. It is Noetherian in finite dimension. Left and right
translation by a fixed unit are polynomial maps, so multiplication is
separately continuous. Joint continuity is deliberately not claimed.
-/

@[expose] public section

namespace SymPlGH

variable {K X : Type*} [Field K] [Fintype X] [DecidableEq X]

def matrixUnitCoordinates
    (u : (Matrix X X K)ˣ) : X × X → K :=
  matrixCoordinates (u : Matrix X X K)

/-- The topology on matrix units induced by the polynomial topology on their coordinates. -/
@[instance_reducible]
noncomputable def matrixUnitPolynomialTopology :
    TopologicalSpace (Matrix X X K)ˣ :=
  TopologicalSpace.induced
    (matrixUnitCoordinates (K := K) (X := X))
    (affinePolynomialTopology (X × X) K)

/-- The polynomial topology on invertible matrices is Noetherian. -/
theorem matrixUnitPolynomialTopology_noetherian :
    @TopologicalSpace.NoetherianSpace (Matrix X X K)ˣ
      (matrixUnitPolynomialTopology (K := K) (X := X)) := by
  letI : TopologicalSpace (X × X → K) :=
    affinePolynomialTopology (X × X) K
  letI : TopologicalSpace (Matrix X X K)ˣ :=
    matrixUnitPolynomialTopology
  letI : TopologicalSpace.NoetherianSpace (X × X → K) :=
    affinePolynomialTopology_noetherian
  exact (Topology.IsInducing.induced
    (matrixUnitCoordinates (K := K) (X := X))).noetherianSpace

/-- Coordinates of right multiplication by a fixed matrix. -/
noncomputable def rightMultiplyPolynomial (A : Matrix X X K) :
    X × X → MvPolynomial (X × X) K :=
  fun ij => ∑ middle : X,
    MvPolynomial.X (ij.1, middle) *
      MvPolynomial.C (A middle ij.2)

omit [DecidableEq X] in
/-- Right multiplication as a polynomial map. -/
theorem polynomialTupleMap_rightMultiply
    (A B : Matrix X X K) :
    polynomialTupleMap (rightMultiplyPolynomial A)
      (matrixCoordinates B) = matrixCoordinates (B * A) := by
  funext ij
  simp [polynomialTupleMap, rightMultiplyPolynomial,
    matrixCoordinates, Matrix.mul_apply]

end SymPlGH
