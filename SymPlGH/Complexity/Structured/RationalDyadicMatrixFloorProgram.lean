module

public import SymPlGH.Complexity.Structured.RationalDyadicFloorProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid dyadic rounding of rational vectors and matrices

The complete physical precision list is retained while each framed
coordinate is rounded downward. The outer row and inner cell frames
fix the matrix output shape.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalDyadicMatrixFloorProgram.Q := ratBitEncoding
open RationalDyadicMatrixFloorProgram
abbrev RationalDyadicMatrixFloorProgram.QL := listBitEncoding Q
abbrev RationalDyadicMatrixFloorProgram.QLL := listBitEncoding QL
abbrev RationalDyadicMatrixFloorProgram.N := natBitEncoding
abbrev RationalDyadicMatrixFloorProgram.NL := listBitEncoding N

/-- Round each physically present rational coordinate to the dyadic
grid paid by the retained precision list. -/
noncomputable def rationalDyadicRowFloorProgram :
    Program (List ℚ × List ℕ) (List ℚ)
      (prodBitEncoding QL NL) QL :=
  (retainedWordRow
    (rationalDyadicFloorProgram.comp
      (swapProduct NL Q))).comp
    (swapProduct QL NL)

/-- The program applies dyadic flooring at the given precision to every entry of a row. -/
@[simp] theorem rationalDyadicRowFloorProgram_run
    (row : List ℚ) (precision : List ℕ) :
    rationalDyadicRowFloorProgram.run
        (row, precision) =
      row.map fun value =>
        rationalDyadicFloorProgram.run
          (value, precision) := by
  simp [rationalDyadicRowFloorProgram]

/-- Round each entry of every physically framed rational matrix row to
the same source-paid dyadic grid. -/
noncomputable def rationalDyadicMatrixFloorProgram :
    Program (List (List ℚ) × List ℕ)
      (List (List ℚ))
      (prodBitEncoding QLL NL) QLL :=
  (retainedWordRow
    (rationalDyadicRowFloorProgram.comp
      (swapProduct NL QL))).comp
    (swapProduct QLL NL)

/-- The program applies dyadic flooring at the given precision to every entry of a matrix. -/
@[simp] theorem rationalDyadicMatrixFloorProgram_run
    (rows : List (List ℚ))
    (precision : List ℕ) :
    rationalDyadicMatrixFloorProgram.run
        (rows, precision) =
      rows.map fun row =>
        row.map fun value =>
          rationalDyadicFloorProgram.run
            (value, precision) := by
  simp [rationalDyadicMatrixFloorProgram]

end SymPlGH.Complexity.Structured
