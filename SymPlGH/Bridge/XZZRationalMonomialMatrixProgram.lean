module

public import SymPlGH.Complexity.Structured.RationalListProduct
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid rational monomial rows for XZZ interpolation

The physical graph block printer supplies rational endpoint triples.
Unary marker rows pay for the exponents of every homogeneous
monomial. This module prints the resulting rational evaluation matrix
using the standard-TM2 framed product and retained-row
machines. The graph source must supply polynomially many endpoint
triples and marker rows of polynomial encoded length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev XZZRationalMonomialMatrixProgram.Q := ratBitEncoding
open XZZRationalMonomialMatrixProgram
abbrev XZZRationalMonomialMatrixProgram.U := listBitEncoding unitBitEncoding
abbrev XZZRationalMonomialMatrixProgram.QQ := prodBitEncoding Q Q
abbrev XZZRationalMonomialMatrixProgram.Q3 := prodBitEncoding QQ Q
abbrev XZZRationalMonomialMatrixProgram.UU := prodBitEncoding U U
abbrev XZZRationalMonomialMatrixProgram.U3 := prodBitEncoding UU U
abbrev XZZRationalMonomialMatrixProgram.Input := prodBitEncoding Q3 U3

/-- Exact rational exponentiation with one physical unit marker per
factor. The marker list is the charged unary exponent. -/
noncomputable def xzzRationalPowerMarkersProgram :
    Program (ℚ × List Unit) ℚ (prodBitEncoding Q U) Q :=
  rationalListProduct.comp
    (retainedWordRow
      (projectFirst Q unitBitEncoding))

/-- The marker power program returns `value ^ markers.length`. -/
@[simp] theorem xzzRationalPowerMarkersProgram_run
    (value : ℚ) (markers : List Unit) :
    xzzRationalPowerMarkersProgram.run (value, markers) =
      value ^ markers.length := by
  simp [xzzRationalPowerMarkersProgram, List.prod_replicate]

/-- One source-paid homogeneous monomial. Both the three values and
all three unary exponents are physically present in the input. -/
noncomputable def xzzRationalMonomialEntryProgram :
    Program (((ℚ × ℚ) × ℚ) ×
      ((List Unit × List Unit) × List Unit)) ℚ Input Q := by
  let values := projectFirst Q3 U3
  let exponents := projectSecond Q3 U3
  let firstValues := (projectFirst QQ Q).comp values
  let firstExponents := (projectFirst UU U).comp exponents
  let x := (projectFirst Q Q).comp firstValues
  let y := (projectSecond Q Q).comp firstValues
  let z := (projectSecond QQ Q).comp values
  let a := (projectFirst U U).comp firstExponents
  let b := (projectSecond U U).comp firstExponents
  let c := (projectSecond UU U).comp exponents
  let xa := xzzRationalPowerMarkersProgram.comp (x.fanout a)
  let yb := xzzRationalPowerMarkersProgram.comp (y.fanout b)
  let zc := xzzRationalPowerMarkersProgram.comp (z.fanout c)
  exact rationalMultiplication.comp
    ((rationalMultiplication.comp (xa.fanout yb)).fanout zc)

/-- The monomial entry program returns `x ^ a.length * y ^ b.length * z ^ c.length`. -/
@[simp] theorem xzzRationalMonomialEntryProgram_run
    (x y z : ℚ) (a b c : List Unit) :
    xzzRationalMonomialEntryProgram.run
      (((x, y), z), ((a, b), c)) =
      x ^ a.length * y ^ b.length * z ^ c.length := by
  simp [xzzRationalMonomialEntryProgram]

/-- Print all monomials of one endpoint triple in the supplied
exponent order. -/
noncomputable def xzzRationalMonomialRowProgram :
    Program (((ℚ × ℚ) × ℚ) ×
      List ((List Unit × List Unit) × List Unit))
      (List ℚ) (prodBitEncoding Q3 (listBitEncoding U3))
      (listBitEncoding Q) :=
  retainedWordRow xzzRationalMonomialEntryProgram

/-- The monomial row program lists, for each exponent triple `(a, b, c)`, the value `x ^ a * y ^ b
    * z ^ c` at the given values `(x, y, z)`, exponents being list lengths. -/
@[simp] theorem xzzRationalMonomialRowProgram_run
    (values : (ℚ × ℚ) × ℚ)
    (exponents : List ((List Unit × List Unit) × List Unit)) :
    xzzRationalMonomialRowProgram.run (values, exponents) =
      exponents.map fun e =>
        values.1.1 ^ e.1.1.length *
          values.1.2 ^ e.1.2.length *
            values.2 ^ e.2.length := by
  rcases values with ⟨⟨x, y⟩, z⟩
  simp [xzzRationalMonomialRowProgram]

/-- Print the full rational interpolation matrix from one shared
exponent schedule and the physical endpoint triple row. -/
noncomputable def xzzRationalMonomialMatrixProgram :
    Program
      (List ((List Unit × List Unit) × List Unit) ×
        List ((ℚ × ℚ) × ℚ))
      (List (List ℚ))
      (prodBitEncoding (listBitEncoding U3)
        (listBitEncoding Q3))
      (listBitEncoding (listBitEncoding Q)) := by
  let row := xzzRationalMonomialRowProgram.comp
    (swapProduct (listBitEncoding U3) Q3)
  exact retainedWordRow row

/-- The monomial matrix program returns the matrix whose row for a value triple `(x, y, z)` lists
    `x ^ a * y ^ b * z ^ c` for each exponent triple `(a, b, c)`, exponents being list lengths. -/
@[simp] theorem xzzRationalMonomialMatrixProgram_run
    (exponents : List ((List Unit × List Unit) × List Unit))
    (values : List ((ℚ × ℚ) × ℚ)) :
    xzzRationalMonomialMatrixProgram.run (exponents, values) =
      values.map fun v => exponents.map fun e =>
        v.1.1 ^ e.1.1.length *
          v.1.2 ^ e.1.2.length *
            v.2 ^ e.2.length := by
  simp [xzzRationalMonomialMatrixProgram]

end SymPlGH.Bridge
