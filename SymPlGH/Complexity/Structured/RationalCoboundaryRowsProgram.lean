module

public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Finite

/-!
# Source-paid ordered-triangle coboundary matrix

Each triangle supplies the physical indices of its ordered edges
`01`, `12`, and `02`. A framed edge-marker list pays for every column.
The printed entry is `1` at `12`, `-1` at `02`, and `1` at `01`,
with coefficients added if edge indices coincide.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalCoboundaryRowsProgram.N := natBitEncoding
open RationalCoboundaryRowsProgram
abbrev RationalCoboundaryRowsProgram.U := unitBitEncoding
abbrev RationalCoboundaryRowsProgram.UL := listBitEncoding U
abbrev RationalCoboundaryRowsProgram.Q := ratBitEncoding
abbrev RationalCoboundaryRowsProgram.QL := listBitEncoding Q
abbrev RationalCoboundaryRowsProgram.QLL := listBitEncoding QL
abbrev RationalCoboundaryRowsProgram.Triangle := (ℕ × ℕ) × ℕ
abbrev RationalCoboundaryRowsProgram.TriangleEncoding := prodBitEncoding (prodBitEncoding N N) N
abbrev RationalCoboundaryRowsProgram.CellEncoding := prodBitEncoding TriangleEncoding N
abbrev RationalCoboundaryRowsProgram.RowEncoding := prodBitEncoding TriangleEncoding UL
abbrev RationalCoboundaryRowsProgram.MatrixEncoding := prodBitEncoding UL (listBitEncoding TriangleEncoding)

/-- Exact rational coefficient of one ordered triangle at one edge. -/
def rationalCoboundaryCoefficient (triangle : Triangle) (edge : ℕ) : ℚ :=
  (if edge = triangle.1.2 then 1 else 0) -
    (if edge = triangle.2 then 1 else 0) +
      (if edge = triangle.1.1 then 1 else 0)

/-- A finite Boolean-to-rational conversion gives the indicator used
after the checked binary-natural equality machine. -/
noncomputable def rationalIndicatorProgram :
    Program Bool ℚ boolBitEncoding Q :=
  ofFiniteDomain boolBitEncoding Q
    (fun bit => if bit then 1 else 0)

/-- The program sends a Boolean to the rational one or zero. -/
@[simp] theorem rationalIndicatorProgram_run (bit : Bool) :
    rationalIndicatorProgram.run bit = if bit then 1 else 0 := rfl

/-- Print one coboundary-matrix entry from the triangle indices and
one physical edge position. -/
noncomputable def rationalCoboundaryCellProgram :
    Program (Triangle × ℕ) ℚ CellEncoding Q := by
  let triangle := projectFirst TriangleEncoding N
  let edge := projectSecond TriangleEncoding N
  let firstTwo := (projectFirst (prodBitEncoding N N) N).comp triangle
  let edge01 := (projectFirst N N).comp firstTwo
  let edge12 := (projectSecond N N).comp firstTwo
  let edge02 := (projectSecond (prodBitEncoding N N) N).comp triangle
  let value (which : Program (Triangle × ℕ) ℕ CellEncoding N) :=
    rationalIndicatorProgram.comp (equal.comp (edge.fanout which))
  let first := value edge12
  let middle := value edge02
  let last := value edge01
  exact rationalAddition.comp
    ((rationalSubtraction.comp (first.fanout middle)).fanout last)

/-- The program computes the coboundary coefficient of the triangle at the edge. -/
@[simp] theorem rationalCoboundaryCellProgram_run
    (triangle : Triangle) (edge : ℕ) :
    rationalCoboundaryCellProgram.run (triangle, edge) =
      rationalCoboundaryCoefficient triangle edge := by
  simp [rationalCoboundaryCellProgram,
    rationalCoboundaryCoefficient]

/-- The edge-marker frames supply the column indices; a binary edge
count alone would not pay for a variable-length output row. -/
noncomputable def rationalCoboundaryRowProgram :
    Program (Triangle × List Unit) (List ℚ)
      RowEncoding QL := by
  let triangle := projectFirst TriangleEncoding UL
  let markers := projectSecond TriangleEncoding UL
  let indices :=
    (mapFramedList (projectFirst N U)).comp
      ((enumerateFramedList U).comp markers)
  exact (retainedWordRow rationalCoboundaryCellProgram).comp
    (triangle.fanout indices)

/-- The program prints the coboundary row of the triangle, one entry per edge marker. -/
@[simp] theorem rationalCoboundaryRowProgram_run
    (triangle : Triangle) (markers : List Unit) :
    rationalCoboundaryRowProgram.run (triangle, markers) =
      (List.range markers.length).map
        (rationalCoboundaryCoefficient triangle) := by
  simp [rationalCoboundaryRowProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    List.map_coe_finRange_eq_range, Function.comp_def]

/-- Print every coboundary row. The physical triangle and edge lists
bound the two nested scans. -/
noncomputable def rationalCoboundaryRowsProgram :
    Program (List Unit × List Triangle)
      (List (List ℚ)) MatrixEncoding QLL := by
  let markers := projectFirst UL (listBitEncoding TriangleEncoding)
  let triangles := projectSecond UL (listBitEncoding TriangleEncoding)
  let row := rationalCoboundaryRowProgram.comp
    (swapProduct UL TriangleEncoding)
  exact (retainedWordRow row).comp (markers.fanout triangles)

/-- The program prints the rational coboundary matrix of the triangles, one column per edge marker. -/
@[simp] theorem rationalCoboundaryRowsProgram_run
    (markers : List Unit) (triangles : List Triangle) :
    rationalCoboundaryRowsProgram.run (markers, triangles) =
      triangles.map fun triangle =>
        (List.range markers.length).map
          (rationalCoboundaryCoefficient triangle) := by
  simp [rationalCoboundaryRowsProgram]

end SymPlGH.Complexity.Structured
