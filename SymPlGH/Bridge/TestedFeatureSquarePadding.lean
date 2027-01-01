module

public import SymPlGH.Bridge.RowPivotSchurProfileStep

/-!
# Square padding of tested candidate-feature rows

The effective feature search tests a finite ordered list of genuine
candidate labels against a finite ordered list of monomial coordinates.
The tested list can be fixed after an adaptive run. This module embeds
their rectangular feature table into one square matrix by adding zero
rows and columns. Every actual row/column entry is preserved literally.

The square matrix has an empty-prefix Schur profile, so the generic
minor-height invariant has a concrete original matrix. Linking the
compact builder's stored rows to successive profile pivots and
bounding the tested feature words are separate steps.
-/

@[expose] public section

namespace SymPlGH.Bridge

variable {F A I : Type*}

/-- The minimum square side length that holds every tested row and
every supplied feature coordinate. -/
def testedFeatureSquareSize
    (tested : List A) (coordinateOrder : List I) : ℕ :=
  max tested.length coordinateOrder.length

/-- The number of tested candidates is at most the square size. -/
theorem tested_length_le_squareSize
    (tested : List A) (coordinateOrder : List I) :
    tested.length ≤ testedFeatureSquareSize tested coordinateOrder :=
  Nat.le_max_left _ _

/-- The number of coordinates is at most the square size. -/
theorem coordinate_length_le_squareSize
    (tested : List A) (coordinateOrder : List I) :
    coordinateOrder.length ≤
      testedFeatureSquareSize tested coordinateOrder :=
  Nat.le_max_right _ _

/-- The original row's numeric position inside the padded square. -/
def testedFeatureRowIndex
    (tested : List A) (coordinateOrder : List I) :
    Fin tested.length →
      Fin (testedFeatureSquareSize tested coordinateOrder) :=
  Fin.castLE (tested_length_le_squareSize tested coordinateOrder)

/-- The original coordinate's numeric position inside the padded
square. -/
def testedFeatureColumnIndex
    (tested : List A) (coordinateOrder : List I) :
    Fin coordinateOrder.length →
      Fin (testedFeatureSquareSize tested coordinateOrder) :=
  Fin.castLE (coordinate_length_le_squareSize tested coordinateOrder)

/-- The row index keeps its value. -/
@[simp] theorem testedFeatureRowIndex_val
    (tested : List A) (coordinateOrder : List I)
    (row : Fin tested.length) :
    (testedFeatureRowIndex tested coordinateOrder row).val =
      row.val :=
  rfl

/-- The column index keeps its value. -/
@[simp] theorem testedFeatureColumnIndex_val
    (tested : List A) (coordinateOrder : List I)
    (column : Fin coordinateOrder.length) :
    (testedFeatureColumnIndex tested coordinateOrder column).val =
      column.val :=
  rfl

/-- An actual rectangular feature table, zero padded to a square.
Its values are field-level data; no encoded table-production claim is
made here. -/
def testedFeatureSquareMatrix [Zero F]
    (feature : A → I → F)
    (tested : List A) (coordinateOrder : List I) :
    Matrix
      (Fin (testedFeatureSquareSize tested coordinateOrder))
      (Fin (testedFeatureSquareSize tested coordinateOrder)) F :=
  fun row column =>
    if hrow : row.val < tested.length then
      if hcolumn : column.val < coordinateOrder.length then
        feature (tested.get ⟨row.val, hrow⟩)
          (coordinateOrder.get ⟨column.val, hcolumn⟩)
      else 0
    else 0

/-- Every tested candidate and supplied coordinate occurs at its
literal numeric position, with no permutation or change of value. -/
@[simp] theorem testedFeatureSquareMatrix_actual
    [Zero F]
    (feature : A → I → F)
    (tested : List A) (coordinateOrder : List I)
    (row : Fin tested.length)
    (column : Fin coordinateOrder.length) :
    testedFeatureSquareMatrix feature tested coordinateOrder
        (testedFeatureRowIndex tested coordinateOrder row)
        (testedFeatureColumnIndex tested coordinateOrder column) =
      feature (tested.get row) (coordinateOrder.get column) := by
  simp [testedFeatureSquareMatrix,
    testedFeatureRowIndex, testedFeatureColumnIndex]

end SymPlGH.Bridge
