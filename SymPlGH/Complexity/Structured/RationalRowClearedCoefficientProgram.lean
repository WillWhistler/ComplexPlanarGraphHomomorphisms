module

public import SymPlGH.Complexity.Structured.RationalRowCommonDenominator
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid cleared integer coefficient

From a binary common denominator and one canonical rational input,
this standard TM2 program performs exact natural division by the
reduced denominator, casts the quotient to an integer, and multiplies
by the reduced numerator. Its result is the integer coefficient used
by the rational-row equivalence theorem.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalRowClearedCoefficientProgram.Input :=
  prodBitEncoding natBitEncoding ratBitEncoding
open RationalRowClearedCoefficientProgram

/-- Print one cleared integer coefficient from the supplied common
denominator and rational coefficient. The program is total even when
the supplied denominator is not divisible by the reduced one. -/
noncomputable def rationalClearedCoefficientProgram :
    Program (ℕ × ℚ) ℤ Input intBitEncoding := by
  let common := projectFirst natBitEncoding ratBitEncoding
  let q := projectSecond natBitEncoding ratBitEncoding
  let denominator := rationalDenominatorProgram.comp q
  let quotient :=
    (projectFirst natBitEncoding natBitEncoding).comp
      (naturalDivMod.comp (common.fanout denominator))
  let quotientInt := naturalToInteger.comp quotient
  let numerator :=
    (projectFirst intBitEncoding natBitEncoding).comp
      (rationalPartsProgram.comp q)
  exact integerMultiplication.comp
    (quotientInt.fanout numerator)

/-- The program computes the cleared integer coefficient of a rational for the common denominator. -/
@[simp] theorem rationalClearedCoefficientProgram_run
    (D : ℕ) (q : ℚ) :
    rationalClearedCoefficientProgram.run (D, q) =
      SymPlGH.Core.rationalClearedCoefficient D q := by
  simp [rationalClearedCoefficientProgram,
    SymPlGH.Core.rationalClearedCoefficient]

/-- Print a complete integer equality row from a framed rational
coefficient list and rational right-hand side. The common denominator
is computed once and retained through the coefficient map. -/
noncomputable def rationalListClearedRowProgram :
    Program (List ℚ × ℚ) (List ℤ × ℤ)
      (prodBitEncoding
        (listBitEncoding ratBitEncoding) ratBitEncoding)
      (prodBitEncoding
        (listBitEncoding intBitEncoding) intBitEncoding) := by
  let RL := listBitEncoding ratBitEncoding
  let inputEncoding := prodBitEncoding RL ratBitEncoding
  let coeff := projectFirst RL ratBitEncoding
  let rhs := projectSecond RL ratBitEncoding
  let D := rationalListCommonDenominatorProgram
  let entries := (retainedWordRow
    rationalClearedCoefficientProgram).comp
      (D.fanout coeff)
  let rhsCleared := rationalClearedCoefficientProgram.comp
    (D.fanout rhs)
  exact entries.fanout rhsCleared

/-- The program multiplies a rational equality row by its common denominator and returns the
    integer row and right-hand side. -/
@[simp] theorem rationalListClearedRowProgram_run
    (coeff : List ℚ) (rhs : ℚ) :
    rationalListClearedRowProgram.run (coeff, rhs) =
      let D := rhs.den * (coeff.map Rat.den).prod
      (coeff.map
        (SymPlGH.Core.rationalClearedCoefficient D),
       SymPlGH.Core.rationalClearedCoefficient D rhs) := by
  simp [rationalListClearedRowProgram,
    rationalListCommonDenominatorProgram_run]

/-- The printed finite row is the exact integer row used by the
matrix-system equivalence theorem. -/
theorem rationalListClearedRowProgram_fin
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (r : Fin m) :
    rationalListClearedRowProgram.run
      (List.ofFn (A r), b r) =
      (List.ofFn
        (SymPlGH.Core.rationalMatrixClearedCoefficients A b r),
       SymPlGH.Core.rationalMatrixClearedRHS A b r) := by
  rw [rationalListClearedRowProgram_run]
  simp only [List.map_ofFn, Fin.prod_ofFn]
  rfl

/-- Clear every row of an arbitrary framed rational equality system
with a standard TM2. Each row keeps its own positive denominator. -/
noncomputable def rationalMatrixClearingProgram :
    Program (List (List ℚ × ℚ)) (List (List ℤ × ℤ))
      (listBitEncoding
        (prodBitEncoding
          (listBitEncoding ratBitEncoding) ratBitEncoding))
      (listBitEncoding
        (prodBitEncoding
          (listBitEncoding intBitEncoding) intBitEncoding)) :=
  mapFramedList rationalListClearedRowProgram

/-- The program clears denominators in every equality row. -/
@[simp] theorem rationalMatrixClearingProgram_run
    (rows : List (List ℚ × ℚ)) :
    rationalMatrixClearingProgram.run rows =
      rows.map rationalListClearedRowProgram.run := rfl

/-- On finite matrices the printed rows match the integer system
whose rational solution set was proved equal to the original one. -/
theorem rationalMatrixClearingProgram_fin
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalMatrixClearingProgram.run
      (List.ofFn fun r => (List.ofFn (A r), b r)) =
      List.ofFn fun r =>
        (List.ofFn
          (SymPlGH.Core.rationalMatrixClearedCoefficients A b r),
         SymPlGH.Core.rationalMatrixClearedRHS A b r) := by
  rw [rationalMatrixClearingProgram_run]
  simp only [List.map_ofFn]
  congr 1
  funext r
  exact rationalListClearedRowProgram_fin A b r

end SymPlGH.Complexity.Structured
