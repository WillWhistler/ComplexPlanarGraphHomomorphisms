module

public import SymPlGH.Bridge.TestedFeatureSquarePadding
public import SymPlGH.Core.BoundedMonomialSuppliedActionTable
public import SymPlGH.Core.PositiveMatrixWordCoordinateHeight
public import SymPlGH.Core.BoundedMonomialFeatures
/-!
# Original Schur word size for tested positive matrix-word features

The candidate rows are a supplied finite list of positive words. A
uniform bound on their lengths, together with the fixed-presentation
feature-height theorem, bounds every actual matrix entry. The generic
square-padding theorem then bounds the entire original matrix word.
No enumeration of all short words or machine producing their feature
values is assumed here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem

variable {d : ℕ} (P : Presentation d)
  {X A : Type} [Fintype X] [DecidableEq X]

/-- The square original table of exactly the tested positive-word
features and exactly the supplied bounded-monomial coordinates. -/
def testedPositiveWordFeatureSquare
    (generators : A → Matrix X X P.K)
    (degree : ℕ)
    (testedWords : List (List A))
    (coordinateOrder :
      List (BoundedMonomialExponent (X × X) degree)) :
    Matrix
      (Fin (testedFeatureSquareSize testedWords coordinateOrder))
      (Fin (testedFeatureSquareSize testedWords coordinateOrder)) P.K :=
  testedFeatureSquareMatrix
    (fun word e =>
      directBoundedMonomialFeatureVector (F := P.K) degree
        (matrixCoordinates
          (positiveMatrixWord generators word)) e)
    testedWords coordinateOrder

/-- No tested positive-word feature entry changes under padding. -/
@[simp] theorem testedPositiveWordFeatureSquare_actual
    (generators : A → Matrix X X P.K)
    (degree : ℕ)
    (testedWords : List (List A))
    (coordinateOrder :
      List (BoundedMonomialExponent (X × X) degree))
    (row : Fin testedWords.length)
    (column : Fin coordinateOrder.length) :
    testedPositiveWordFeatureSquare P generators degree
        testedWords coordinateOrder
        (testedFeatureRowIndex testedWords coordinateOrder row)
        (testedFeatureColumnIndex testedWords
          coordinateOrder column) =
      directBoundedMonomialFeatureVector (F := P.K) degree
        (matrixCoordinates
          (positiveMatrixWord generators
            (testedWords.get row)))
        (coordinateOrder.get column) :=
  testedFeatureSquareMatrix_actual _ _ _ _ _

end SymPlGH.Bridge
