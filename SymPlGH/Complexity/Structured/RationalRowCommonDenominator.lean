module

public import SymPlGH.Complexity.Structured.RawRational
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.NaturalListProduct
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Core.Rational.RationalRowDenominatorClearing
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Source-paid common denominator of a rational equality row

The program reads one framed rational coefficient list and one
rational right-hand side, extracts their canonical positive
denominators, and multiplies them. It supplies the machine stage of
the exact denominator-clearing adapter. Printing the cleared integer
row uses division and signed multiplication separately.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalRowCommonDenominator.R := ratBitEncoding
open RationalRowCommonDenominator
abbrev RationalRowCommonDenominator.RL := listBitEncoding R
abbrev RationalRowCommonDenominator.Input := prodBitEncoding RL R

/-- The canonical denominator is read directly from the rational
encoding by a standard TM2 program. -/
noncomputable def rationalDenominatorProgram :
    Program ℚ ℕ R natBitEncoding :=
  (projectSecond intBitEncoding natBitEncoding).comp
    rationalPartsProgram

/-- The program returns the denominator of a rational. -/
@[simp] theorem rationalDenominatorProgram_run (q : ℚ) :
    rationalDenominatorProgram.run q = q.den := rfl

/-- A standard TM2 computes a common positive denominator for all
coefficients and the right-hand side of one finite rational row. -/
noncomputable def rationalListCommonDenominatorProgram :
    Program (List ℚ × ℚ) ℕ Input natBitEncoding := by
  let coeff := projectFirst RL R
  let rhs := projectSecond RL R
  let coeffDen := (mapFramedList rationalDenominatorProgram).comp coeff
  let rhsDen := rationalDenominatorProgram.comp rhs
  let coeffProduct := naturalListProduct.comp coeffDen
  exact multiplication.comp (rhsDen.fanout coeffProduct)

/-- The program returns the product of the denominators of the coefficients and the right-hand
    side. -/
@[simp] theorem rationalListCommonDenominatorProgram_run
    (coeff : List ℚ) (rhs : ℚ) :
    rationalListCommonDenominatorProgram.run (coeff, rhs) =
      rhs.den * (coeff.map Rat.den).prod := by
  have hden : rationalDenominatorProgram.run = Rat.den := by
    funext q
    rfl
  simp [rationalListCommonDenominatorProgram, hden]

end SymPlGH.Complexity.Structured
