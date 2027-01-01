module

public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram
public import SymPlGH.Complexity.Structured.RationalRowOperationProgram

/-!
# Source-paid rank-one rational matrix arithmetic

Framed rows and columns supply the work for the matrix-vector product,
quadratic form, outer product and matrix row update used by a central
ellipsoid cut. The programs are total on unequal row lengths; their
fixed-size matrix interpretation is a separate finite bridge.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixRankOneProgram.Q := ratBitEncoding
open RationalMatrixRankOneProgram
abbrev RationalMatrixRankOneProgram.QL := listBitEncoding Q
abbrev RationalMatrixRankOneProgram.QLL := listBitEncoding QL

/-- Print `cᵀ A c` from physically framed rational matrix rows and a
framed column. -/
noncomputable def rationalQuadraticFormProgram :
    Program (List (List ℚ) × List ℚ) ℚ
      (prodBitEncoding QLL QL) Q := by
  let rows := projectFirst QLL QL
  let column := projectSecond QLL QL
  let image := rationalMatrixVectorProgram.comp
    (rows.fanout column)
  exact rationalDotProductProgram.comp
    (column.fanout image)

/-- The program computes the quadratic form `xᵀ A x`. -/
@[simp] theorem rationalQuadraticFormProgram_run
    (rows : List (List ℚ)) (column : List ℚ) :
    rationalQuadraticFormProgram.run (rows, column) =
      rationalDotProductProgram.run
        (column,
          rationalMatrixVectorProgram.run
            (rows, column)) := by
  simp [rationalQuadraticFormProgram]

/-- Print the outer product of two framed rational columns. The first
column supplies the row count and the second supplies every row width. -/
noncomputable def rationalOuterProductProgram :
    Program (List ℚ × List ℚ) (List (List ℚ))
      (prodBitEncoding QL QL) QLL :=
  (retainedWordRow
    (rationalListScaleProgram.comp
      (swapProduct QL Q))).comp
    (swapProduct QL QL)

/-- The program computes the outer product of two rational vectors. -/
@[simp] theorem rationalOuterProductProgram_run
    (left right : List ℚ) :
    rationalOuterProductProgram.run
        (left, right) =
      left.map fun entry =>
        right.map (entry * ·) := by
  simp [rationalOuterProductProgram]

/-- Scale each physically present matrix entry by one retained rational
scalar. -/
noncomputable def rationalMatrixScaleProgram :
    Program (ℚ × List (List ℚ)) (List (List ℚ))
      (prodBitEncoding Q QLL) QLL :=
  retainedWordRow rationalListScaleProgram

/-- The program multiplies every matrix entry by the scalar. -/
@[simp] theorem rationalMatrixScaleProgram_run
    (scalar : ℚ) (rows : List (List ℚ)) :
    rationalMatrixScaleProgram.run
        (scalar, rows) =
      rows.map fun row => row.map (scalar * ·) := by
  simp [rationalMatrixScaleProgram]

/-- Update a target matrix row from a source row and a retained scalar.
The target row supplies every output coordinate. -/
noncomputable def rationalMatrixAxpyRowProgram :
    Program (ℚ × (List ℚ × List ℚ)) (List ℚ)
      (prodBitEncoding Q
        (prodBitEncoding QL QL)) QL := by
  let scalar := projectFirst Q (prodBitEncoding QL QL)
  let pair := projectSecond Q (prodBitEncoding QL QL)
  let target := (projectFirst QL QL).comp pair
  let source := (projectSecond QL QL).comp pair
  exact rationalListAxpyProgram.comp
    ((scalar.fanout source).fanout target)

/-- The row program adds the scalar times the source row to the target row. -/
@[simp] theorem rationalMatrixAxpyRowProgram_run
    (scalar : ℚ) (target source : List ℚ) :
    rationalMatrixAxpyRowProgram.run
        (scalar, (target, source)) =
      rationalListAxpyProgram.run
        ((scalar, source), target) := by
  simp [rationalMatrixAxpyRowProgram]

/-- Print `target + scalar • source` from framed rational matrices. The
target's physical row and cell frames fix the output shape; missing
source rows and cells contribute zero. -/
noncomputable def rationalMatrixAxpyProgram :
    Program ((ℚ × List (List ℚ)) ×
      List (List ℚ)) (List (List ℚ))
      (prodBitEncoding
        (prodBitEncoding Q QLL) QLL) QLL := by
  let control := projectFirst
    (prodBitEncoding Q QLL) QLL
  let scalar := (projectFirst Q QLL).comp control
  let source := (projectSecond Q QLL).comp control
  let target := projectSecond
    (prodBitEncoding Q QLL) QLL
  let pairs := (zipFramedListsWithDefault
    QL QL []).comp (target.fanout source)
  exact (retainedWordRow
    rationalMatrixAxpyRowProgram).comp
      (scalar.fanout pairs)

/-- The program adds the scalar times the source matrix to the target matrix, row by row. -/
@[simp] theorem rationalMatrixAxpyProgram_run
    (scalar : ℚ)
    (source target : List (List ℚ)) :
    rationalMatrixAxpyProgram.run
        ((scalar, source), target) =
      (target.mapIdx fun index row =>
        (row, source[index]?.getD [])).map
          fun pair => rationalListAxpyProgram.run
            ((scalar, pair.2), pair.1) := by
  simp [rationalMatrixAxpyProgram]

end SymPlGH.Complexity.Structured
