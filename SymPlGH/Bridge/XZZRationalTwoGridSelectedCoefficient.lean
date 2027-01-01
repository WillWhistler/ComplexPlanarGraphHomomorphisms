module

public import SymPlGH.Bridge.XZZRationalTwoGridProgram
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Paid selected coefficient of the XZZ two-grid interpolation

The graph reduction needs one coefficient of the two-parameter cover
polynomial.  This program applies the checked rational grid solver and
then reads a physically framed output position.  The index is supplied
as a natural number; its derivation from the six graph histograms is a
separate graph theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Matrix

abbrev Q_xZZRationalTwoGridSelectedCoefficient := ratBitEncoding
abbrev QL_xZZRationalTwoGridSelectedCoefficient := listBitEncoding Q_xZZRationalTwoGridSelectedCoefficient
abbrev XZZRationalTwoGridSelectedCoefficient.Q3 := prodBitEncoding (prodBitEncoding Q_xZZRationalTwoGridSelectedCoefficient Q_xZZRationalTwoGridSelectedCoefficient) Q_xZZRationalTwoGridSelectedCoefficient
open XZZRationalTwoGridSelectedCoefficient
abbrev U_xZZRationalTwoGridSelectedCoefficient := listBitEncoding unitBitEncoding
abbrev XZZRationalTwoGridSelectedCoefficient.U3 := prodBitEncoding (prodBitEncoding U_xZZRationalTwoGridSelectedCoefficient U_xZZRationalTwoGridSelectedCoefficient) U_xZZRationalTwoGridSelectedCoefficient
abbrev XZZRationalTwoGridSelectedCoefficient.GridInput :=
  prodBitEncoding (listBitEncoding U3) (listBitEncoding Q3)
abbrev XZZRationalTwoGridSelectedCoefficient.PairInput := prodBitEncoding GridInput GridInput
abbrev XZZRationalTwoGridSelectedCoefficient.InterpolationInput :=
  prodBitEncoding PairInput QL_xZZRationalTwoGridSelectedCoefficient

/-- Read one coefficient from the paid rational two-grid solve.
Out-of-range indices return zero, so the program is total. -/
noncomputable def xzzRationalGridSelectedCoefficientProgram :
    Program
      (ℕ ×
        (((List ((List Unit × List Unit) × List Unit) ×
              List ((ℚ × ℚ) × ℚ)) ×
            (List ((List Unit × List Unit) × List Unit) ×
              List ((ℚ × ℚ) × ℚ))) × List ℚ))
      ℚ (prodBitEncoding natBitEncoding InterpolationInput) Q_xZZRationalTwoGridSelectedCoefficient :=
  (selectFramedListGetD Q_xZZRationalTwoGridSelectedCoefficient 0).comp
    (xzzRationalTwoGridInterpolationProgram.mapSecond natBitEncoding)

/-- The selected coefficient program reads one coefficient of the two-grid interpolation. -/
@[simp] theorem xzzRationalGridSelectedCoefficientProgram_run
    (index : ℕ)
    (firstExponents secondExponents :
      List ((List Unit × List Unit) × List Unit))
    (firstValues secondValues : List ((ℚ × ℚ) × ℚ))
    (answers : List ℚ) :
    xzzRationalGridSelectedCoefficientProgram.run
      (index, (((firstExponents, firstValues),
        (secondExponents, secondValues)), answers)) =
      (xzzRationalTwoGridInterpolationProgram.run
        (((firstExponents, firstValues),
          (secondExponents, secondValues)), answers))[index]?.getD 0 := by
  simp only [xzzRationalGridSelectedCoefficientProgram,
    Program.comp_run, Program.mapSecond_run,
    selectFramedListGetD_run]

end SymPlGH.Bridge
