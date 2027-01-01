module

public import SymPlGH.Bridge.XZZRationalMonomialMatrixProgram
public import SymPlGH.Bridge.XZZRationalSquareSolveProgram

/-!
# Costed arithmetic recovery from XZZ endpoint triples

The graph side supplies one endpoint triple for each physical block
length and a common row of unary exponent markers. The monomial
printer constructs the rational square interpolation matrix; the
costed rational solver recovers its coefficient vector from
the oracle answer row. Nonsingularity and equality of the supplied
triples to the physical device sequence are separate graph theorems.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical

abbrev Q_xZZRationalInterpolationProgram := ratBitEncoding
abbrev U_xZZRationalInterpolationProgram := listBitEncoding unitBitEncoding
abbrev XZZRationalInterpolationProgram.Q3 := prodBitEncoding (prodBitEncoding Q_xZZRationalInterpolationProgram Q_xZZRationalInterpolationProgram) Q_xZZRationalInterpolationProgram
open XZZRationalInterpolationProgram
abbrev XZZRationalInterpolationProgram.U3 := prodBitEncoding (prodBitEncoding U_xZZRationalInterpolationProgram U_xZZRationalInterpolationProgram) U_xZZRationalInterpolationProgram
abbrev XZZRationalInterpolationProgram.MatrixInput :=
  prodBitEncoding (listBitEncoding U3) (listBitEncoding Q3)
abbrev Input_xZZRationalInterpolationProgram :=
  prodBitEncoding MatrixInput (listBitEncoding Q_xZZRationalInterpolationProgram)

/-- Source-paid rational interpolation arithmetic. -/
noncomputable def xzzRationalInterpolationProgram :
    Program
      ((List ((List Unit × List Unit) × List Unit) ×
        List ((ℚ × ℚ) × ℚ)) × List ℚ)
      (List ℚ) Input_xZZRationalInterpolationProgram (listBitEncoding Q_xZZRationalInterpolationProgram) := by
  let source := projectFirst MatrixInput (listBitEncoding Q_xZZRationalInterpolationProgram)
  let answers := projectSecond MatrixInput (listBitEncoding Q_xZZRationalInterpolationProgram)
  let rows := xzzRationalMonomialMatrixProgram.comp source
  exact xzzRationalSquareSolveProgram.comp (rows.fanout answers)

/-- The interpolation program solves the square monomial system for the answers. -/
@[simp] theorem xzzRationalInterpolationProgram_run
    (exponents : List ((List Unit × List Unit) × List Unit))
    (values : List ((ℚ × ℚ) × ℚ))
    (answers : List ℚ) :
    xzzRationalInterpolationProgram.run
      ((exponents, values), answers) =
      xzzRationalSquareSolveProgram.run
        (xzzRationalMonomialMatrixProgram.run
          (exponents, values), answers) := by
  simp [xzzRationalInterpolationProgram]

/-- The finite matrix written by the paid monomial row program. -/
def xzzRationalEndpointMatrix
    {n : ℕ}
    (exponents : Fin n → (List Unit × List Unit) × List Unit)
    (values : Fin n → (ℚ × ℚ) × ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i j =>
    (values i).1.1 ^ (exponents j).1.1.length *
      (values i).1.2 ^ (exponents j).1.2.length *
        (values i).2 ^ (exponents j).2.length

/-- On finitely many exponents and values, the monomial matrix program returns the list form of the
    endpoint matrix. -/
theorem xzzRationalMonomialMatrixProgram_finite
    {n : ℕ}
    (exponents : Fin n → (List Unit × List Unit) × List Unit)
    (values : Fin n → (ℚ × ℚ) × ℚ) :
    xzzRationalMonomialMatrixProgram.run
      (List.ofFn exponents, List.ofFn values) =
      List.ofFn fun i : Fin n =>
        List.ofFn (xzzRationalEndpointMatrix exponents values i) := by
  simp only [xzzRationalMonomialMatrixProgram_run,
    List.map_ofFn, Function.comp_def]
  apply List.ofFn_inj.mpr
  funext i
  rfl

end SymPlGH.Bridge
