module

public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.UnaryFixedPowerOfTwo
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Encoding.Rational

/-!
# Source-paid determinant precision for central ellipsoid cuts

The dimension and completed-cut count are read from physical list
frames. Unary arithmetic prints a quadratic number of markers, which
are mapped to zero-valued dyadic-precision frames.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH

abbrev RationalEllipsoidDeterminantPrecisionProgram.QL := listBitEncoding ratBitEncoding
open RationalEllipsoidDeterminantPrecisionProgram
abbrev RationalEllipsoidDeterminantPrecisionProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidDeterminantPrecisionProgram.NL := listBitEncoding natBitEncoding
abbrev RationalEllipsoidDeterminantPrecisionProgram.Input := prodBitEncoding QL UL

/-- Print `16(n+k+1)²` dyadic precision frames from a center row of
length `n` and `k` physical completed-cut markers. -/
noncomputable def rationalEllipsoidDeterminantPrecisionProgram :
    Program (List ℚ × List Unit) (List ℕ) Input NL := by
  let dimension : Program _ _ Input unaryNatBitEncoding :=
    (framedListLengthUnary ratBitEncoding).comp
      (projectFirst QL UL)
  let completed : Program _ _ Input unaryNatBitEncoding :=
    (framedListLengthUnary unitBitEncoding).comp
      (projectSecond QL UL)
  let width := successorUnary.comp
    (addUnary.comp (dimension.fanout completed))
  let squared := mulUnary.comp (width.fanout width)
  let precision := (fixedPowerOfTwoUnary 4).comp squared
  exact ((mapFramedList
    (constant unitBitEncoding natBitEncoding 0)).comp
      unaryMarkers).comp precision

/-- The program prints `16 (n + k + 1) ^ 2` zero markers, where `n` is the dimension and `k` the
    number of completed cuts. -/
@[simp] theorem rationalEllipsoidDeterminantPrecisionProgram_run
    (center : List ℚ) (completed : List Unit) :
    rationalEllipsoidDeterminantPrecisionProgram.run
        (center, completed) =
      List.replicate
        (16 * (center.length + completed.length + 1) ^ 2) 0 := by
  simp [rationalEllipsoidDeterminantPrecisionProgram,
    unaryMarkers, pow_two]

end SymPlGH.Complexity.Structured
